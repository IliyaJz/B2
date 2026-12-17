#include "b2_gpu_common.cuh"

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

using namespace b2_gpu;

#define CUDA_CHECK(call)                                                      \
  do {                                                                        \
    cudaError_t err = (call);                                                 \
    if (err != cudaSuccess) {                                                 \
      fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__,        \
              cudaGetErrorString(err));                                       \
      exit(1);                                                                \
    }                                                                         \
  } while (0)

// Descriptors use canonical (slot,tag) words even for compressed roots.
__host__ __device__ uint32_t compress_root(uint64_t word, uint32_t tags) {
  return root_slot(word) * tags + root_tag(word);
}

__host__ __device__ uint64_t expand_root(uint32_t word, uint32_t tags) {
  return root_pack(word / tags, word % tags);
}

__device__ uint64_t load_root(DeviceState st, uint32_t q) {
  if (!st.packed) return ld_sc_gpu(&st.roots[q]);
  uint32_t value;
  fence_sc_gpu();
  asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(value) : "l"(st.packed + q) : "memory");
  return expand_root(value, st.T);
}

__device__ bool publish(DeviceState st, uint32_t q, uint64_t h, uint64_t des) {
  if (!st.packed) return cas_sc_gpu(&st.roots[q], h, des) == h;
  uint32_t expected = compress_root(h, st.T);
  fence_sc_gpu();
  uint32_t old;
  asm volatile("atom.cas.acq_rel.gpu.global.b32 %0, [%1], %2, %3;"
               : "=r"(old) : "l"(st.packed+q), "r"(expected), "r"(compress_root(des, st.T)) : "memory");
  fence_sc_gpu();
  return old == expected;
}

__device__ void gpu_visit_offer(DeviceState st, uint32_t idx, uint32_t helper_t) {
  uint64_t w = ld_sc_gpu(&st.D[idx]);
  if (dir_kind(w) != DIR_OFFER) return;
  uint32_t issuer = dir_offer_issuer(w);
  uint32_t label = dir_offer_label(w);
  if (issuer == helper_t || issuer >= st.P) return;

  st_sc_gpu(&st.H[helper_t], helper_pack_active(issuer, label));
  if (ld_sc_gpu(&st.D[idx]) != w) {
    st_sc_gpu(&st.H[helper_t], helper_pack_empty());
    return;
  }

  uint32_t dq = static_cast<uint32_t>(ld_sc_gpu(&st.desc_q[issuer]));
  uint64_t dh = ld_sc_gpu(&st.desc_h[issuer]);
  uint64_t dj_word = ld_sc_gpu(&st.desc_j[issuer]);
  uint32_t dx = root_slot(dh);
  uint32_t dj = root_slot(dj_word);

  if (ld_sc_gpu(&st.D[idx]) != w) {
    st_sc_gpu(&st.H[helper_t], helper_pack_empty());
    return;
  }

  uint64_t current = load_root(st, dq);
  if (root_slot(current) == dj) {
    cas_sc_gpu(&st.D[idx], w, dir_pack_free(dx));
  } else if (current != dh) {
    cas_sc_gpu(&st.D[idx], w, dir_pack_free(dj));
  } else {
    if (ann_kind(ld_sc_gpu(&st.A[issuer])) == ANN_CANCELED)
      cas_sc_gpu(&st.D[idx], w, dir_pack_free(dj));
  }
  st_sc_gpu(&st.H[helper_t], helper_pack_empty());
}

__global__ void b2_transform_kernel(DeviceState st) {
  uint32_t tid = blockIdx.x * blockDim.x + threadIdx.x;
  if (tid >= st.P) return;

  uint64_t* my_copy = st.priv_copy + static_cast<size_t>(tid) * st.nwords;
  uint64_t* my_out  = st.priv_out  + static_cast<size_t>(tid) * st.nwords;
  uint64_t* my_A    = st.snap_A    + static_cast<size_t>(tid) * st.P;
  uint64_t* my_H    = st.snap_H    + static_cast<size_t>(tid) * st.P;

  bool designated = (st.variant == VARIANT_RETENTION) || (tid < st.d);
  uint64_t rng = static_cast<uint64_t>(st.seed) * 1000003ULL + tid * 7919ULL + 17ULL;

  uint64_t c_retries = 0, c_dir_sc = 0, c_dir_rlx = 0, c_fences = 0, c_torn = 0;
  uint64_t t_start = clock64();

  for (uint32_t op = 0; op < st.ops_per_thread; ++op) {
    rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
    uint32_t q = static_cast<uint32_t>((rng * 2685821657736338717ULL) % st.R);
    uint32_t pass_cursor = static_cast<uint32_t>(rng % st.S);

    while (true) {
      uint64_t h = load_root(st, q);
      uint32_t x = root_slot(h);
      uint32_t x_tag = root_tag(h);
      st_sc_gpu(&st.A[tid], ann_pack(ANN_PIN, x, 0));
      uint64_t v = load_root(st, q);
      if (v != h) {
        st_sc_gpu(&st.A[tid], ann_pack(ANN_NONE, 0, 0));
        c_retries++;
        continue;
      }

      // Ordinary global payload copy (synchronized via acquiring root load)
      const uint64_t* src = st.payload + static_cast<size_t>(x) * st.nwords;
      for (uint32_t w = 0; w < st.nwords; ++w) my_copy[w] = src[w];

      uint64_t old_seq = 0;
      if (!payload_verify(my_copy, st.nwords, q, &old_seq)) c_torn++;

      if (st.stall_cycles > 0 && ((op + tid) % 10 == 0)) {
        uint64_t s0 = clock64();
        while (clock64() - s0 < st.stall_cycles) {}
      }

      if (st.variant == VARIANT_COMPACT_OFFER) {
        for (uint32_t step = 0; step < st.S; ++step) {
          uint32_t idx = (pass_cursor + step) % st.S;
          uint64_t hint = ld_rlx_gpu(&st.D[idx]);
          c_dir_rlx++;
          if (dir_kind(hint) == DIR_OFFER) gpu_visit_offer(st, idx, tid);
        }
      }

      st_sc_gpu(&st.A[tid],
                designated ? ann_pack(ANN_KEEP, x, x_tag) : ann_pack(ANN_PREP, x, x_tag));

      payload_encode(my_out, st.nwords, q, old_seq + 1ULL, tid);

      bool covered = (st.variant != VARIANT_COMBINED_APPENDIX_A);
      bool committed = false;

      for (uint32_t m = 0; m < st.S; ++m) {
        uint32_t idx = (pass_cursor + m) % st.S;
        uint64_t w = ld_sc_gpu(&st.D[idx]);
        c_dir_sc++;
        if (dir_kind(w) == DIR_OFFER) {
          if (st.variant != VARIANT_RETENTION) gpu_visit_offer(st, idx, tid);
          continue;
        }
        if (dir_kind(w) != DIR_FREE) continue;
        uint32_t j = dir_free_slot(w);
        if (j == x) continue;

        if (cas_sc_gpu(&st.D[idx], w, dir_pack_busy()) != w) continue;

        if (!covered) {
          for (uint32_t k = m + 1; k < st.S; ++k) {
            uint32_t sidx = (pass_cursor + k) % st.S;
            uint64_t hint = ld_rlx_gpu(&st.D[sidx]);
            c_dir_rlx++;
            if (dir_kind(hint) == DIR_OFFER) gpu_visit_offer(st, sidx, tid);
          }
          covered = true;
        }

        // Fence G -> relaxed A/H -> Fence J
        fence_sc_gpu();
        c_fences++;
        for (uint32_t u = 0; u < st.P; ++u) {
          if (u == tid) continue;
          my_A[u] = ld_rlx_gpu(&st.A[u]);
          if (!designated) my_H[u] = ld_rlx_gpu(&st.H[u]);
        }
        fence_sc_gpu();
        c_fences++;

        bool j_pinned = false;
        uint64_t used_mask = 0ULL;
        for (uint32_t u = 0; u < st.P; ++u) {
          if (u == tid) continue;
          uint64_t aw = my_A[u];
          uint64_t ak = ann_kind(aw);
          if (ak == ANN_PIN && ann_slot(aw) == j) { j_pinned = true; break; }
          if ((ak == ANN_KEEP || ak == ANN_ARMED) &&
              ann_slot(aw) == j) {
            uint32_t tu = ann_tag(aw);
            if (tu < 64) used_mask |= (1ULL << tu);
          }
        }

        int chosen_tag = -1;
        if (!j_pinned) {
          for (uint32_t b = 0; b < st.T; ++b) {
            if ((used_mask & (1ULL << b)) == 0ULL) { chosen_tag = static_cast<int>(b); break; }
          }
        }

        for (uint32_t u = 0; chosen_tag >= 0 && u < st.P; ++u) {
          if (u == tid) continue;
          uint64_t a = my_A[u];
          if ((ann_kind(a) == ANN_PREP || ann_kind(a) == ANN_STAGED) &&
              ann_slot(a) == j &&
              cas_sc_gpu(&st.A[u], a, ann_pack(ANN_CANCELED, 0, 0)) != a)
            chosen_tag = -1;
        }
        if (chosen_tag < 0) {
          st_sc_gpu(&st.D[idx], dir_pack_free(j));
          if (!designated && ann_kind(ld_sc_gpu(&st.A[tid])) == ANN_CANCELED) break;
          continue;
        }

        uint32_t chosen_label = 0;
        if (!designated) {
          for (uint32_t cand = 0; cand <= st.P; ++cand) {
            bool busy_lbl = false;
            for (uint32_t u = 0; u < st.P; ++u) {
              if (u == tid) continue;
              uint64_t hw = my_H[u];
              if (!helper_is_empty(hw) && helper_issuer(hw) == tid && helper_label(hw) == cand) {
                busy_lbl = true; break;
              }
            }
            if (!busy_lbl) { chosen_label = cand; break; }
          }
        }

        // Ordinary global payload write
        uint64_t* dst = st.payload + static_cast<size_t>(j) * st.nwords;
        for (uint32_t k = 0; k < st.nwords; ++k) dst[k] = my_out[k];

        if (designated) {
          uint64_t des = root_pack(j, static_cast<uint32_t>(chosen_tag));
          if (publish(st, q, h, des)) {
            st_sc_gpu(&st.D[idx], dir_pack_free(x));
            st_sc_gpu(&st.A[tid], ann_pack(ANN_NONE, 0, 0));
            committed = true;
            break;
          } else {
            st_sc_gpu(&st.D[idx], dir_pack_free(j));
            st_sc_gpu(&st.A[tid], ann_pack(ANN_NONE, 0, 0));
            break;
          }
        } else {
          uint64_t des = root_pack(j, static_cast<uint32_t>(chosen_tag));
          uint64_t exp_prep = ann_pack(ANN_PREP, x, x_tag);
          if (cas_sc_gpu(&st.A[tid], exp_prep, ann_pack(ANN_STAGED, x, x_tag)) != exp_prep) {
            st_sc_gpu(&st.D[idx], dir_pack_free(j));
            st_sc_gpu(&st.A[tid], ann_pack(ANN_NONE, 0, 0));
            break;
          }

          st_sc_gpu(&st.desc_q[tid], q);
          st_sc_gpu(&st.desc_h[tid], h);
          st_sc_gpu(&st.desc_j[tid], des);

          uint64_t offer_w = dir_pack_offer(tid, chosen_label);
          st_sc_gpu(&st.D[idx], offer_w);

          uint64_t exp_staged = ann_pack(ANN_STAGED, x, x_tag);
          bool armed = (cas_sc_gpu(&st.A[tid], exp_staged, ann_pack(ANN_ARMED, x, x_tag)) == exp_staged);
          bool root_ok = false;
          if (armed) {
            root_ok = (publish(st, q, h, des));
          }

          uint32_t ret_slot = root_ok ? x : j;
          cas_sc_gpu(&st.D[idx], offer_w, dir_pack_free(ret_slot));
          st_sc_gpu(&st.A[tid], ann_pack(ANN_NONE, 0, 0));
          if (root_ok) committed = true;
          break;
        }
      }

      if (committed) break;
      st_sc_gpu(&st.A[tid], ann_pack(ANN_NONE, 0, 0));
      c_retries++;
      pass_cursor = (pass_cursor + 1) % st.S;
    }
  }

  st.out_retries[tid] = c_retries;
  st.out_dir_sc[tid]  = c_dir_sc;
  st.out_dir_rlx[tid] = c_dir_rlx;
  st.out_fences[tid]  = c_fences;
  st.out_torn[tid]    = c_torn;
  st.out_cycles[tid]  = clock64() - t_start;
}

static const char* vname(uint32_t v) {
  if (v == VARIANT_RETENTION) return "retention";
  if (v == VARIANT_COMPACT_OFFER) return "separate";
  return "combined";
}

int main(int argc, char** argv) {
  std::string out_csv = (argc > 1) ? argv[1] : "gpu_bench_raw.csv";

  int dev = 0;
  cudaDeviceProp prop;
  CUDA_CHECK(cudaGetDeviceProperties(&prop, dev));
  int blocks_per_sm = 0;
  CUDA_CHECK(cudaOccupancyMaxActiveBlocksPerMultiprocessor(
      &blocks_per_sm, b2_transform_kernel, 32, 0));

  std::cout << "GPU: " << prop.name << " (SM " << prop.major << "." << prop.minor
            << ", SMs=" << prop.multiProcessorCount
            << ", occupancy_blocks_per_sm_32t=" << blocks_per_sm << ")\n";

  std::cout << "kernelExecTimeoutEnabled=" << prop.kernelExecTimeoutEnabled
            << " maxThreadsPerSM=" << prop.maxThreadsPerMultiProcessor << std::endl;
  std::ofstream out(out_csv);
  out << std::setprecision(10);
  out << "seed,blocks,lanes,root_bits,position,variant,threads,R,f,T,d,M,S,payload_bytes,stall_cycles,"
      << "ops,wall_ms,throughput_ops_s,avg_retries,avg_dir_sc_probes,avg_dir_rlx_hints,"
      << "avg_sc_fences,torn_reads,conservation_ok,occupancy_blocks_per_sm\n";

  struct Pt {
    uint32_t blocks, lanes, R, T, L, bits;
    uint32_t P = blocks * lanes;
    uint32_t f = 2, d = 0, ops = 10, stall = 0;
  };
  std::vector<Pt> pts;
  for (uint32_t blocks : {2, 4, 16, 32})
    for (uint32_t roots : {8, 16, 32})
      for (uint32_t tags : {4, 16})
        for (uint32_t bytes : {1024, 4096})
          for (uint32_t bits : {32, 64})
            pts.push_back({blocks, blocks <= 4 ? 16u : 32u / blocks, roots, tags, bytes, bits});

  // geometry control: same P and root stream, then fewer roots and real savings.
  for (uint32_t blocks : {2,16,32}) {
    pts.push_back({blocks,32/blocks,32,4,4096,32,32,2,0,64,0});
    pts.push_back({blocks,32/blocks,4,1,256,64,32,4,2,128,0});
  }
  pts.push_back({8,1,8,2,1024,32,8,4,0,512,0});
  for (const auto& pt : pts) {
    CUDA_CHECK(cudaOccupancyMaxActiveBlocksPerMultiprocessor(
        &blocks_per_sm, b2_transform_kernel, pt.lanes, 0));
    for (uint32_t seed = 0; seed <= 15; ++seed) {
      for (uint32_t position = 0; position < 3; ++position) {
        uint32_t v = (position + seed + 2) % 3;
        uint32_t eff_d = (v == VARIANT_RETENTION) ? pt.f : std::min(pt.d, pt.f);
        uint32_t M = pt.R + pt.f + 1 + (eff_d / pt.T);
        uint32_t S = M - pt.R;
        uint32_t nwords = pt.L / 8;

        if (!pt.T || pt.T>64 || pt.P<=pt.f || pt.d>pt.P || M>=0x80000000u ||
            (uint64_t)M*pt.T > (1ULL<<32)) return 3;
        DeviceState st{};
        st.variant = v; st.R = pt.R; st.f = pt.f; st.T = pt.T; st.d = pt.d;
        st.P = pt.P; st.M = M; st.S = S; st.nwords = nwords;
        st.ops_per_thread = pt.ops; st.stall_cycles = pt.stall; st.seed = seed;

        if (pt.bits == 32) CUDA_CHECK(cudaMalloc(&st.packed, pt.R * 4));
        else CUDA_CHECK(cudaMalloc(&st.roots, pt.R * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.D, S * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.A, pt.P * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.H, pt.P * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.desc_q, pt.P * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.desc_h, pt.P * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.desc_j, pt.P * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.payload, M * nwords * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.priv_copy, pt.P * nwords * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.priv_out, pt.P * nwords * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.snap_A, pt.P * pt.P * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.snap_H, pt.P * pt.P * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.out_retries, pt.P * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.out_dir_sc, pt.P * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.out_dir_rlx, pt.P * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.out_fences, pt.P * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.out_torn, pt.P * sizeof(uint64_t)));
        CUDA_CHECK(cudaMalloc(&st.out_cycles, pt.P * sizeof(uint64_t)));

        std::vector<uint64_t> h_roots(pt.R), h_D(S), h_payload(M * nwords, 0);
        for (uint32_t q = 0; q < pt.R; ++q) {
          h_roots[q] = root_pack(q, 0);
          payload_encode(h_payload.data() + q * nwords, nwords, q, 1ULL, 0U);
        }
        for (uint32_t i = 0; i < S; ++i) h_D[i] = dir_pack_free(pt.R + i);

        std::vector<uint32_t> packed(pt.R);
        if (st.packed) {
          for (uint32_t q = 0; q < pt.R; ++q) packed[q] = compress_root(h_roots[q], pt.T);
          CUDA_CHECK(cudaMemcpy(st.packed, packed.data(), pt.R * 4, cudaMemcpyHostToDevice));
        } else CUDA_CHECK(cudaMemcpy(st.roots, h_roots.data(), pt.R * 8, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(st.D, h_D.data(), S * 8, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(st.payload, h_payload.data(), M * nwords * 8, cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(st.A, 0, pt.P * 8));
        CUDA_CHECK(cudaMemset(st.H, 0, pt.P * 8));

        cudaEvent_t ev0, ev1;
        CUDA_CHECK(cudaEventCreate(&ev0));
        CUDA_CHECK(cudaEventCreate(&ev1));
        CUDA_CHECK(cudaEventRecord(ev0));
        b2_transform_kernel<<<pt.blocks, pt.lanes>>>(st);
        CUDA_CHECK(cudaEventRecord(ev1));
        CUDA_CHECK(cudaEventSynchronize(ev1));

        float wall_ms = 0.0f;
        CUDA_CHECK(cudaEventElapsedTime(&wall_ms, ev0, ev1));

        std::vector<uint64_t> r_ret(pt.P), r_sc(pt.P), r_rlx(pt.P), r_fen(pt.P), r_torn(pt.P);
        CUDA_CHECK(cudaMemcpy(r_ret.data(), st.out_retries, pt.P * 8, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(r_sc.data(), st.out_dir_sc, pt.P * 8, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(r_rlx.data(), st.out_dir_rlx, pt.P * 8, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(r_fen.data(), st.out_fences, pt.P * 8, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(r_torn.data(), st.out_torn, pt.P * 8, cudaMemcpyDeviceToHost));

        // Quiescent conservation check
        if (st.packed) {
          CUDA_CHECK(cudaMemcpy(packed.data(), st.packed, pt.R * 4, cudaMemcpyDeviceToHost));
          for (uint32_t q = 0; q < pt.R; ++q) h_roots[q] = expand_root(packed[q], pt.T);
        } else CUDA_CHECK(cudaMemcpy(h_roots.data(), st.roots, pt.R * 8, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_D.data(), st.D, S * 8, cudaMemcpyDeviceToHost));
        std::vector<uint32_t> seen(M, 0);
        bool cons_ok = true;
        std::vector<uint64_t> A(pt.P), H(pt.P), expected(pt.R, 1);
        CUDA_CHECK(cudaMemcpy(A.data(), st.A, pt.P * 8, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(H.data(), st.H, pt.P * 8, cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_payload.data(), st.payload, M * nwords * 8, cudaMemcpyDeviceToHost));
        for (uint32_t t = 0; t < pt.P; ++t) {
          if (A[t] || H[t]) cons_ok = false;
          uint64_t rng = seed * 1000003ULL + t * 7919ULL + 17ULL;
          for (uint32_t op = 0; op < pt.ops; ++op) {
            rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
            ++expected[(rng * 2685821657736338717ULL) % pt.R];
          }
        }
        for (uint32_t q = 0; q < pt.R; ++q) {
          uint32_t s = root_slot(h_roots[q]);
          uint64_t seq = 0;
          if (s >= M || root_tag(h_roots[q]) >= pt.T ||
              !payload_verify(h_payload.data() + s * nwords, nwords, q, &seq) ||
              seq != expected[q]) cons_ok = false;
          if (s >= M) cons_ok = false; else seen[s]++;
        }
        for (uint32_t i = 0; i < S; ++i) {
          if (dir_kind(h_D[i]) != DIR_FREE) cons_ok = false;
          else { uint32_t s = dir_free_slot(h_D[i]); if (s >= M) cons_ok = false; else seen[s]++; }
        }
        for (uint32_t s = 0; s < M; ++s) if (seen[s] != 1) cons_ok = false;

        uint64_t tot_ops = static_cast<uint64_t>(pt.P) * pt.ops;
        uint64_t s_ret = 0, s_sc = 0, s_rlx = 0, s_fen = 0, s_torn = 0;
        for (uint32_t i = 0; i < pt.P; ++i) {
          s_ret += r_ret[i]; s_sc += r_sc[i]; s_rlx += r_rlx[i];
          s_fen += r_fen[i]; s_torn += r_torn[i];
        }
        double tput = (wall_ms > 0.0f) ? (tot_ops * 1000.0 / wall_ms) : 0.0;

        out << seed << "," << pt.blocks << "," << pt.lanes << "," << pt.bits << "," << position << "," << vname(v) << "," << pt.P << ","
            << pt.R << "," << pt.f << "," << pt.T << "," << pt.d << ","
            << M << "," << S << "," << pt.L << "," << pt.stall << ","
            << tot_ops << "," << wall_ms << "," << tput << ","
            << (double)s_ret / tot_ops << "," << (double)s_sc / tot_ops << ","
            << (double)s_rlx / tot_ops << "," << (double)s_fen / tot_ops << ","
            << s_torn << "," << (cons_ok ? 1 : 0) << "," << blocks_per_sm << "\n";

        out.flush();
        if (!out || !cons_ok || s_torn) return 2;
        cudaEventDestroy(ev0); cudaEventDestroy(ev1);
        cudaFree(st.packed); cudaFree(st.roots); cudaFree(st.D); cudaFree(st.A); cudaFree(st.H);
        cudaFree(st.desc_q); cudaFree(st.desc_h); cudaFree(st.desc_j);
        cudaFree(st.payload); cudaFree(st.priv_copy); cudaFree(st.priv_out);
        cudaFree(st.snap_A); cudaFree(st.snap_H);
        cudaFree(st.out_retries); cudaFree(st.out_dir_sc); cudaFree(st.out_dir_rlx);
        cudaFree(st.out_fences); cudaFree(st.out_torn); cudaFree(st.out_cycles);
      }
    }
  }
  std::cout << "GPU benchmark complete -> " << out_csv << "\n";
  return 0;
}
