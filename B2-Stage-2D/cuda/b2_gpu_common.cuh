#pragma once

#include <cstdint>
#include <cuda_runtime.h>

// ============================================================================
// B2 Stage 2D — CUDA / PTX Common Primitives (Mutually Inclusive .gpu Scope)
// ============================================================================
// Requires SM 70+ (Volta / Turing / Ampere / Ada / Hopper) for:
//   1. Independent Thread Scheduling (ITS)
//   2. PTX ISA 6.0+ memory consistency model (.acquire.gpu / .release.gpu / .sc.gpu)
// ============================================================================

#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ < 700)
#error "B2 GPU evaluation requires SM 70+ (Independent Thread Scheduling & PTX .gpu scope)"
#endif

namespace b2_gpu {

enum Variant : uint32_t {
  VARIANT_RETENTION = 0,          // §5 helper-free retention
  VARIANT_COMPACT_OFFER = 1,      // §4 + §7.1 streaming separate preflight
  VARIANT_COMBINED_APPENDIX_A = 2 // Combined pass.1 combined search + preflight
};

// Exact 64-bit word packing (matches cpp/b2_protocol.hpp and §9.1)
__host__ __device__ __forceinline__ uint64_t root_pack(uint32_t slot, uint32_t tag) {
  return (static_cast<uint64_t>(tag) << 32) | static_cast<uint64_t>(slot);
}
__host__ __device__ __forceinline__ uint32_t root_slot(uint64_t w) {
  return static_cast<uint32_t>(w & 0xFFFFFFFFULL);
}
__host__ __device__ __forceinline__ uint32_t root_tag(uint64_t w) {
  return static_cast<uint32_t>(w >> 32);
}

static constexpr uint64_t DIR_FREE  = 0ULL;
static constexpr uint64_t DIR_BUSY  = 1ULL;
static constexpr uint64_t DIR_OFFER = 2ULL;

__host__ __device__ __forceinline__ uint64_t dir_pack_free(uint32_t j) {
  return (DIR_FREE << 62) | static_cast<uint64_t>(j);
}
__host__ __device__ __forceinline__ uint64_t dir_pack_busy() {
  return (DIR_BUSY << 62);
}
__host__ __device__ __forceinline__ uint64_t dir_pack_offer(uint32_t issuer, uint32_t label) {
  return (DIR_OFFER << 62) |
         ((static_cast<uint64_t>(label) & 0x3FFFFFFFULL) << 32) |
         static_cast<uint64_t>(issuer);
}
__host__ __device__ __forceinline__ uint64_t dir_kind(uint64_t w) { return w >> 62; }
__host__ __device__ __forceinline__ uint32_t dir_free_slot(uint64_t w) {
  return static_cast<uint32_t>(w & 0xFFFFFFFFULL);
}
__host__ __device__ __forceinline__ uint32_t dir_offer_issuer(uint64_t w) {
  return static_cast<uint32_t>(w & 0xFFFFFFFFULL);
}
__host__ __device__ __forceinline__ uint32_t dir_offer_label(uint64_t w) {
  return static_cast<uint32_t>((w >> 32) & 0x3FFFFFFFULL);
}

static constexpr uint64_t ANN_NONE     = 0ULL;
static constexpr uint64_t ANN_PIN      = 1ULL;
static constexpr uint64_t ANN_KEEP     = 2ULL;
static constexpr uint64_t ANN_PREP     = 3ULL;
static constexpr uint64_t ANN_STAGED   = 4ULL;
static constexpr uint64_t ANN_ARMED    = 5ULL;
static constexpr uint64_t ANN_CANCELED = 6ULL;

__host__ __device__ __forceinline__ uint64_t ann_pack(uint64_t k, uint32_t slot, uint32_t tag) {
  return (k << 61) |
         ((static_cast<uint64_t>(tag) & 0x3FFFFFFFULL) << 31) |
         (static_cast<uint64_t>(slot) & 0x7FFFFFFFULL);
}
__host__ __device__ __forceinline__ uint64_t ann_kind(uint64_t w) { return w >> 61; }
__host__ __device__ __forceinline__ uint32_t ann_slot(uint64_t w) {
  return static_cast<uint32_t>(w & 0x7FFFFFFFULL);
}
__host__ __device__ __forceinline__ uint32_t ann_tag(uint64_t w) {
  return static_cast<uint32_t>((w >> 31) & 0x3FFFFFFFULL);
}

__host__ __device__ __forceinline__ uint64_t helper_pack_empty() { return 0ULL; }
__host__ __device__ __forceinline__ uint64_t helper_pack_active(uint32_t issuer, uint32_t label) {
  return (1ULL << 63) |
         ((static_cast<uint64_t>(label) & 0x7FFFFFFFULL) << 32) |
         static_cast<uint64_t>(issuer);
}
__host__ __device__ __forceinline__ bool helper_is_empty(uint64_t w) { return (w >> 63) == 0ULL; }
__host__ __device__ __forceinline__ uint32_t helper_issuer(uint64_t w) {
  return static_cast<uint32_t>(w & 0xFFFFFFFFULL);
}
__host__ __device__ __forceinline__ uint32_t helper_label(uint64_t w) {
  return static_cast<uint32_t>((w >> 32) & 0x7FFFFFFFULL);
}

// ============================================================================
// Explicit PTX .gpu-Scope Atomic & Fence Primitives
// ============================================================================
__device__ __forceinline__ void fence_sc_gpu() {
  asm volatile("fence.sc.gpu;" ::: "memory");
}

__device__ __forceinline__ uint64_t ld_rlx_gpu(const uint64_t* addr) {
  uint64_t val;
  asm volatile("ld.relaxed.gpu.global.u64 %0, [%1];" : "=l"(val) : "l"(addr) : "memory");
  return val;
}

__device__ __forceinline__ uint64_t ld_acq_gpu(const uint64_t* addr) {
  uint64_t val;
  asm volatile("ld.acquire.gpu.global.u64 %0, [%1];" : "=l"(val) : "l"(addr) : "memory");
  return val;
}

__device__ __forceinline__ uint64_t ld_sc_gpu(const uint64_t* addr) {
  fence_sc_gpu();
  return ld_acq_gpu(addr);
}

__device__ __forceinline__ void st_rel_gpu(uint64_t* addr, uint64_t val) {
  asm volatile("st.release.gpu.global.u64 [%0], %1;" :: "l"(addr), "l"(val) : "memory");
}

__device__ __forceinline__ void st_sc_gpu(uint64_t* addr, uint64_t val) {
  fence_sc_gpu();
  st_rel_gpu(addr, val);
  fence_sc_gpu();
}

__device__ __forceinline__ uint64_t cas_sc_gpu(uint64_t* addr, uint64_t expected, uint64_t desired) {
  uint64_t old;
  fence_sc_gpu();
  asm volatile("atom.cas.acq_rel.gpu.global.b64 %0, [%1], %2, %3;"
               : "=l"(old)
               : "l"(addr), "l"(expected), "l"(desired)
               : "memory");
  fence_sc_gpu();
  return old;
}

// Ordinary multi-word payload checksum (zero atomics inside payload)
static constexpr uint64_t PAYLOAD_MAGIC = 0xB2C0FFEE00000000ULL;

__host__ __device__ __forceinline__ uint64_t payload_cksum(const uint64_t* words, uint32_t nwords) {
  uint64_t h = 14695981039346656037ULL;
  for (uint32_t i = 0; i + 1 < nwords; ++i) {
    h ^= words[i];
    h *= 1099511628211ULL;
  }
  return h;
}

__host__ __device__ __forceinline__ void payload_encode(uint64_t* dst, uint32_t nwords,
                                                        uint32_t root_id, uint64_t seq,
                                                        uint32_t writer_id) {
  dst[0] = PAYLOAD_MAGIC | static_cast<uint64_t>(root_id);
  dst[1] = seq;
  dst[2] = static_cast<uint64_t>(writer_id);
  for (uint32_t i = 3; i + 1 < nwords; ++i) {
    dst[i] = (seq * 0x9E3779B97F4A7C15ULL) ^
             (static_cast<uint64_t>(i) * 0xBF58476D1CE4E5B9ULL) ^
             static_cast<uint64_t>(root_id);
  }
  dst[nwords - 1] = payload_cksum(dst, nwords);
}

__host__ __device__ __forceinline__ bool payload_verify(const uint64_t* buf, uint32_t nwords,
                                                        uint32_t expected_root, uint64_t* out_seq) {
  if ((buf[0] & 0xFFFFFFFF00000000ULL) != PAYLOAD_MAGIC) return false;
  if (static_cast<uint32_t>(buf[0] & 0xFFFFFFFFULL) != expected_root) return false;
  if (buf[nwords - 1] != payload_cksum(buf, nwords)) return false;
  *out_seq = buf[1];
  return true;
}

struct DeviceState {
  uint32_t variant;
  uint32_t R, f, T, d, P, M, S, nwords;
  uint32_t ops_per_thread;
  uint32_t stall_cycles;
  uint32_t seed;
  uint64_t* roots;
  uint32_t* packed;
  uint64_t* D;
  uint64_t* A;
  uint64_t* H;
  uint64_t* desc_q;
  uint64_t* desc_h;
  uint64_t* desc_j;
  uint64_t* payload;       // M * nwords
  uint64_t* priv_copy;     // P * nwords
  uint64_t* priv_out;      // P * nwords
  uint64_t* snap_A;        // P * P
  uint64_t* snap_H;        // P * P
  // Per-thread output counters
  uint64_t* out_retries;
  uint64_t* out_dir_sc;
  uint64_t* out_dir_rlx;
  uint64_t* out_fences;
  uint64_t* out_torn;
  uint64_t* out_cycles;
};

}  // namespace b2_gpu
