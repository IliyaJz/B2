

#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>

#include <thread>
#include <vector>


extern "C" void __VERIFIER_assert_fail(const char*, const char*, int);
#undef assert
#define assert(test) do { if (!(test)) __VERIFIER_assert_fail(#test,__FILE__,__LINE__); } while(0)
template<class T> struct Buffer {
  T storage[32]{};
  Buffer(size_t n=0, int=0) { assert(n<=32); }
  void resize(size_t n) { assert(n<=32); }
  T* data() { return storage; }
  const T* data() const { return storage; }
  T& operator[](size_t i) { assert(i<32); return storage[i]; }
  const T& operator[](size_t i) const { assert(i<32); return storage[i]; }
};
void copy_words(uint64_t* dst, const uint64_t* src, size_t bytes) {
  for(size_t i=0;i<bytes/8;++i) dst[i]=src[i];
}
namespace b2 {


// ============================================================================
// §9.1 Exact 64-Bit Atomic Word Packing
// ============================================================================
static_assert(std::atomic<uint64_t>::is_always_lock_free,
              "64-bit std::atomic must be lock-free for B2 metadata words");

enum class Variant : uint8_t {
  Retention = 0,         // §5 helper-free retention (M = R + f + 1 + floor(f/T))
  CompactOffer = 1,      // §4 + §7.1 streaming variant (separate relaxed preflight)
  CombinedAppendixA = 2  // Combined search and preflight
};

inline const char* variant_name(Variant v) {
  switch (v) {
    case Variant::Retention: return "retention";
    case Variant::CompactOffer: return "compact_offer";
    case Variant::CombinedAppendixA: return "combined_appendix_a";
  }
  return "unknown";
}

// Root word: (slot: 32 bits, tag: 32 bits)
struct RootWord {
  static constexpr uint64_t pack(uint32_t slot, uint32_t tag) noexcept {
    return (static_cast<uint64_t>(tag) << 32) | static_cast<uint64_t>(slot);
  }
  static constexpr uint32_t slot(uint64_t w) noexcept {
    return static_cast<uint32_t>(w & 0xFFFFFFFFULL);
  }
  static constexpr uint32_t tag(uint64_t w) noexcept {
    return static_cast<uint32_t>(w >> 32);
  }
};

// Directory word D[i]:
//   kind (2 bits): 0 = FREE(j), 1 = BUSY, 2 = OFFER(issuer, label)
//   FREE:  bits [31:0] = slot j
//   BUSY:  bits [31:0] = 0
//   OFFER: bits [31:0] = issuer t, bits [61:32] = label l
struct DirWord {
  static constexpr uint64_t KIND_FREE  = 0ULL;
  static constexpr uint64_t KIND_BUSY  = 1ULL;
  static constexpr uint64_t KIND_OFFER = 2ULL;

  static constexpr uint64_t pack_free(uint32_t j) noexcept {
    return (KIND_FREE << 62) | static_cast<uint64_t>(j);
  }
  static constexpr uint64_t pack_busy() noexcept {
    return (KIND_BUSY << 62);
  }
  static constexpr uint64_t pack_offer(uint32_t issuer, uint32_t label) noexcept {
    return (KIND_OFFER << 62) |
           ((static_cast<uint64_t>(label) & 0x3FFFFFFFULL) << 32) |
           static_cast<uint64_t>(issuer);
  }
  static constexpr uint64_t kind(uint64_t w) noexcept { return w >> 62; }
  static constexpr bool is_free(uint64_t w) noexcept { return kind(w) == KIND_FREE; }
  static constexpr bool is_busy(uint64_t w) noexcept { return kind(w) == KIND_BUSY; }
  static constexpr bool is_offer(uint64_t w) noexcept { return kind(w) == KIND_OFFER; }
  static constexpr uint32_t free_slot(uint64_t w) noexcept {
    return static_cast<uint32_t>(w & 0xFFFFFFFFULL);
  }
  static constexpr uint32_t offer_issuer(uint64_t w) noexcept {
    return static_cast<uint32_t>(w & 0xFFFFFFFFULL);
  }
  static constexpr uint32_t offer_label(uint64_t w) noexcept {
    return static_cast<uint32_t>((w >> 32) & 0x3FFFFFFFULL);
  }
};

// Announcement word A[t]:
//   kind (3 bits): 0=NONE, 1=PIN(slot), 2=KEEP(slot,tag), 3=PREP(slot,tag),
//                  4=STAGED(slot,tag), 5=ARMED(slot,tag), 6=CANCELED
//   bits [30:0]  = slot (up to 2^31 - 1)
//   bits [60:31] = tag  (up to 2^30 - 1)
struct AnnWord {
  static constexpr uint64_t KIND_NONE     = 0ULL;
  static constexpr uint64_t KIND_PIN      = 1ULL;
  static constexpr uint64_t KIND_KEEP     = 2ULL;
  static constexpr uint64_t KIND_PREP     = 3ULL;
  static constexpr uint64_t KIND_STAGED   = 4ULL;
  static constexpr uint64_t KIND_ARMED    = 5ULL;
  static constexpr uint64_t KIND_CANCELED = 6ULL;

  static constexpr uint64_t pack(uint64_t k, uint32_t slot, uint32_t tag) noexcept {
    return (k << 61) |
           ((static_cast<uint64_t>(tag) & 0x3FFFFFFFULL) << 31) |
           (static_cast<uint64_t>(slot) & 0x7FFFFFFFULL);
  }
  static constexpr uint64_t pack_none() noexcept { return pack(KIND_NONE, 0, 0); }
  static constexpr uint64_t pack_pin(uint32_t s) noexcept { return pack(KIND_PIN, s, 0); }
  static constexpr uint64_t pack_keep(uint32_t s, uint32_t tag) noexcept { return pack(KIND_KEEP, s, tag); }
  static constexpr uint64_t pack_prep(uint32_t s, uint32_t tag) noexcept { return pack(KIND_PREP, s, tag); }
  static constexpr uint64_t pack_staged(uint32_t s, uint32_t tag) noexcept { return pack(KIND_STAGED, s, tag); }
  static constexpr uint64_t pack_armed(uint32_t s, uint32_t tag) noexcept { return pack(KIND_ARMED, s, tag); }
  static constexpr uint64_t pack_canceled() noexcept { return pack(KIND_CANCELED, 0, 0); }

  static constexpr uint64_t kind(uint64_t w) noexcept { return w >> 61; }
  static constexpr uint32_t slot(uint64_t w) noexcept { return static_cast<uint32_t>(w & 0x7FFFFFFFULL); }
  static constexpr uint32_t tag(uint64_t w) noexcept { return static_cast<uint32_t>((w >> 31) & 0x3FFFFFFFULL); }
};

// Helper word H[t]:
//   bit 63 = occupied flag (0 = EMPTY, 1 = ACTIVE(issuer, label))
//   bits [31:0]  = issuer
//   bits [62:32] = label
struct HelperWord {
  static constexpr uint64_t pack_empty() noexcept { return 0ULL; }
  static constexpr uint64_t pack_active(uint32_t issuer, uint32_t label) noexcept {
    return (1ULL << 63) |
           ((static_cast<uint64_t>(label) & 0x7FFFFFFFULL) << 32) |
           static_cast<uint64_t>(issuer);
  }
  static constexpr bool is_empty(uint64_t w) noexcept { return (w >> 63) == 0ULL; }
  static constexpr uint32_t issuer(uint64_t w) noexcept { return static_cast<uint32_t>(w & 0xFFFFFFFFULL); }
  static constexpr uint32_t label(uint64_t w) noexcept { return static_cast<uint32_t>((w >> 32) & 0x7FFFFFFFULL); }
};

struct Config {
  Variant variant = Variant::CompactOffer;
  uint32_t R = 1;           // live roots
  uint32_t f = 1;           // permanent stop budget (capacity parameter)
  uint32_t T = 1;           // usable tags per slot
  uint32_t d = 0;           // fixed designated callers (for Retention, forced to f)
  uint32_t P = 4;           // exclusive leases / concurrent threads
  uint32_t payload_bytes = 256; // ordinary payload width L (multiple of 8, >= 64)
  bool unsafe_mutant = false;   // negative control: strip PIN/fence protection
};

struct MemoryBudget {
  uint32_t M = 0;
  uint32_t S = 0;
  size_t payload_bytes_total = 0;
  size_t metadata_bytes_total = 0;
  size_t private_bytes_total = 0;
  size_t grand_total_bytes = 0;
  uint32_t logical_meta_words = 0;
};

inline uint32_t compute_capacity(Variant v, uint32_t R, uint32_t f, uint32_t T, uint32_t d) {
  uint32_t eff_d = (v == Variant::Retention) ? f : std::min(d, f);
  return R + f + 1 + (eff_d / T);
}

inline MemoryBudget compute_memory_budget(const Config& cfg) {
  MemoryBudget mb;
  mb.M = compute_capacity(cfg.variant, cfg.R, cfg.f, cfg.T, cfg.d);
  mb.S = mb.M - cfg.R;
  mb.payload_bytes_total = static_cast<size_t>(mb.M) * static_cast<size_t>(cfg.payload_bytes);
  // Per §9.1:
  //   Retention (§5): R + S + 2P logical metadata words (roots, D, A, owner)
  //   Compact / Combined: R + S + 6P logical metadata words (roots, D, A, H, 3 desc fields, owner)
  if (cfg.variant == Variant::Retention) {
    mb.logical_meta_words = cfg.R + mb.S + 2 * cfg.P;
  } else {
    mb.logical_meta_words = cfg.R + mb.S + 6 * cfg.P;
  }
  // Logical model with 8-byte control words, including the root.
  // For actual vector element counts including packed roots, see paired.cpp.
  mb.metadata_bytes_total = static_cast<size_t>(mb.logical_meta_words) * sizeof(uint64_t);
  // Private storage: 2 payload buffers per thread (private copy + private computed output)
  // plus local scan arrays (A_snap + H_snap).
  size_t per_thread_priv = 2 * static_cast<size_t>(cfg.payload_bytes) +
                           static_cast<size_t>(cfg.P) * 2 * sizeof(uint64_t);
  mb.private_bytes_total = static_cast<size_t>(cfg.P) * per_thread_priv;
  mb.grand_total_bytes = mb.payload_bytes_total + mb.metadata_bytes_total + mb.private_bytes_total;
  return mb;
}

// ============================================================================
// Ordinary Multi-Word Payload Integrity Helpers (Zero Atomics Inside Payload)
// ============================================================================
struct PayloadCodec {
  static constexpr uint64_t MAGIC = 0xB2C0FFEE00000000ULL;

  static uint64_t compute_checksum(const uint64_t* words, size_t nwords) noexcept {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i + 1 < nwords; ++i) {
      h ^= words[i];
      h *= 1099511628211ULL;
    }
    return h;
  }

  static void encode(uint64_t* dst, size_t nwords, uint32_t root_id,
                     uint64_t seq, uint32_t writer_id) noexcept {
    dst[0] = MAGIC | static_cast<uint64_t>(root_id);
    dst[1] = seq;
    dst[2] = static_cast<uint64_t>(writer_id);
    for (size_t i = 3; i + 1 < nwords; ++i) {
      dst[i] = (seq * 0x9E3779B97F4A7C15ULL) ^ (static_cast<uint64_t>(i) * 0xBF58476D1CE4E5B9ULL) ^
               static_cast<uint64_t>(root_id);
    }
    dst[nwords - 1] = compute_checksum(dst, nwords);
  }

  static bool verify(const uint64_t* buf, size_t nwords, uint32_t expected_root,
                     uint64_t& out_seq) noexcept {
    if ((buf[0] & 0xFFFFFFFF00000000ULL) != MAGIC) return false;
    if (static_cast<uint32_t>(buf[0] & 0xFFFFFFFFULL) != expected_root) return false;
    uint64_t expected_ck = compute_checksum(buf, nwords);
    if (buf[nwords - 1] != expected_ck) return false;
    out_seq = buf[1];
    return true;
  }
};

struct OpStats {
  bool published = false;
  uint64_t latency_ns = 0;
  uint64_t retries = 0;
  uint64_t dir_sc_probes = 0;
  uint64_t dir_rlx_hints = 0;
  uint64_t ah_rlx_loads = 0;
  uint64_t sc_fences = 0;
  uint64_t visits = 0;
  uint64_t helper_commits = 0;
  bool torn_read = false;
};

// ============================================================================
// B2 Concurrent Protocol Runtime (All 3 Variants)
// ============================================================================
// Packed specialization uses two tag bits and 30 slot bits.
#ifdef B2_PACKED32
using Comparison = uint32_t;
struct ComparisonWord {
  static uint32_t pack(uint32_t x,uint32_t c){return (c<<30)|x;}
  static uint32_t slot(uint32_t h){return h & 0x3fffffff;}
  static uint32_t tag(uint32_t h){return h>>30;}
};
#else
using Comparison = uint64_t;
using ComparisonWord = RootWord;
#endif
#ifdef B2_SCHEDULE
void on_post(unsigned);
#endif
class B2Runtime {
 public:
  explicit B2Runtime(const Config& cfg)
      : cfg_(cfg),
        budget_(compute_memory_budget(cfg)),
        M_(budget_.M),
        S_(budget_.S),
        nwords_(cfg.payload_bytes / sizeof(uint64_t)),
        roots_(cfg.R),
        D_(budget_.S),
        A_(cfg.P),
        H_(cfg.P),
        desc_q_(cfg.P),
        desc_h_(cfg.P),
        desc_j_(cfg.P),
        owner_(cfg.P),
        payload_(static_cast<size_t>(budget_.M) * (cfg.payload_bytes / sizeof(uint64_t)), 0ULL) {
    assert(cfg.payload_bytes >= 64 && (cfg.payload_bytes % 8) == 0);
    assert((cfg.T <= 64 || cfg.P <= 64) && cfg.T >= 1 && cfg.R >= 1 && cfg.P >= 1);

#ifdef B2_PACKED32
    assert(cfg.T<=4 && M_<=1u<<30);
#endif
    // Startup initialization (§7 startup synchronization)
    for (uint32_t q = 0; q < cfg_.R; ++q) {
      roots_[q].store(ComparisonWord::pack(q, 0), std::memory_order_relaxed);
      PayloadCodec::encode(slot_ptr(q), nwords_, q, 1ULL, 0U);
    }
    for (uint32_t i = 0; i < S_; ++i) {
      D_[i].store(DirWord::pack_free(cfg_.R + i), std::memory_order_relaxed);
    }
    for (uint32_t t = 0; t < cfg_.P; ++t) {
      A_[t].store(AnnWord::pack_none(), std::memory_order_relaxed);
      H_[t].store(HelperWord::pack_empty(), std::memory_order_relaxed);
      desc_q_[t].store(0, std::memory_order_relaxed);
      desc_h_[t].store(0, std::memory_order_relaxed);
      desc_j_[t].store(0, std::memory_order_relaxed);
      owner_[t].store(0, std::memory_order_relaxed);
    }
    std::atomic_thread_fence(std::memory_order_seq_cst);
  }

  const Config& config() const noexcept { return cfg_; }
  const MemoryBudget& budget() const noexcept { return budget_; }
  uint32_t M() const noexcept { return M_; }
  uint32_t S() const noexcept { return S_; }

  // Snapshot read (§4): pin -> validate -> ordinary copy -> unpin
  bool read_root(uint32_t lease_t, uint32_t q, Buffer<uint64_t>& priv_buf,
                 uint64_t& out_seq) {
    priv_buf.resize(nwords_);
    for (unsigned attempt=0; attempt<1; ++attempt) {
      uint64_t h = roots_[q].load(std::memory_order_seq_cst);
      uint32_t x = ComparisonWord::slot(h);
      if (!cfg_.unsafe_mutant) {
        A_[lease_t].store(AnnWord::pack_pin(x), std::memory_order_seq_cst);
      }
      uint64_t v = roots_[q].load(std::memory_order_seq_cst);
      if (v == h) {
        // Ordinary payload copy (§7.2 init-to-copy hb)
        copy_words(priv_buf.data(), slot_ptr(x), cfg_.payload_bytes);
        if (!cfg_.unsafe_mutant) {
          A_[lease_t].store(AnnWord::pack_none(), std::memory_order_seq_cst);
        }
        assert(PayloadCodec::verify(priv_buf.data(), nwords_, q, out_seq)); return true;
      }
      if (!cfg_.unsafe_mutant) {
        A_[lease_t].store(AnnWord::pack_none(), std::memory_order_seq_cst);
      }
    }
    return false;
  }

  // Transform root q: reads current payload, increments seq, publishes new slot.
  // stall_us > 0 injects a finite delay inside the copy/post-claim window to test
  // finite-stall resilience (distinct from permanent stops).
  OpStats transform_root(uint32_t lease_t, uint32_t q, bool designated,
                         uint32_t stall_us, uint32_t start_cursor,
                         Buffer<uint64_t>& priv_copy,
                         Buffer<uint64_t>& priv_out,
                         Buffer<uint64_t>& snap_A,
                         Buffer<uint64_t>& snap_H) {
#ifndef B2_NO_OP_CLOCK

#endif
    OpStats st;
    priv_copy.resize(nwords_);
    priv_out.resize(nwords_);
    snap_A.resize(cfg_.P);
    snap_H.resize(cfg_.P);

    if (cfg_.variant == Variant::Retention) {
      designated = true;  // §5 applies designated path to every caller
    }

    uint32_t pass_cursor = start_cursor % S_;

    for (unsigned attempt=0; attempt<1; ++attempt) {
      // 1. Validate & copy (§4)
      uint64_t h = roots_[q].load(std::memory_order_seq_cst);
      uint32_t x = ComparisonWord::slot(h);
      uint32_t x_tag = ComparisonWord::tag(h);
      if (!cfg_.unsafe_mutant) {
        A_[lease_t].store(AnnWord::pack_pin(x), std::memory_order_seq_cst);
      }
      uint64_t v = roots_[q].load(std::memory_order_seq_cst);
      if (v != h) {
        if (!cfg_.unsafe_mutant) {
          A_[lease_t].store(AnnWord::pack_none(), std::memory_order_seq_cst);
        }
        st.retries++;
        continue;
      }

      // Ordinary payload copy
      copy_words(priv_copy.data(), slot_ptr(x), cfg_.payload_bytes);
      uint64_t old_seq = 0;
      if (!PayloadCodec::verify(priv_copy.data(), nwords_, q, old_seq)) {
        st.torn_read = true;
      }

      

      // 2. Separate-preflight visits while still holding PIN(x) (Algorithm 3 line 4)
      if (cfg_.variant == Variant::CompactOffer) {
        for (uint32_t step = 0; step < S_; ++step) {
          uint32_t idx = (pass_cursor + step) % S_;
          uint64_t hint = D_[idx].load(std::memory_order_relaxed);
          st.dir_rlx_hints++;
          if (DirWord::is_offer(hint)) {
            visit_offer(idx, lease_t, st);
          }
        }
      }

      // Switch PIN -> KEEP (designated) or PREP (nondesignated) BEFORE claiming (Algorithm 3 line 5)
      if (!cfg_.unsafe_mutant) {
        if (designated) {
          A_[lease_t].store(AnnWord::pack_keep(x, x_tag), std::memory_order_seq_cst);
        } else {
          A_[lease_t].store(AnnWord::pack_prep(x, x_tag), std::memory_order_seq_cst);
        }
      }

      // Compute private output payload
      PayloadCodec::encode(priv_out.data(), nwords_, q, old_seq + 1ULL, lease_t);

      bool covered = (cfg_.variant != Variant::CombinedAppendixA);
      bool committed = false;

      // Candidate scan loop: position m = 0 .. S-1
      for (uint32_t m = 0; m < S_; ++m) {
        uint32_t idx = (pass_cursor + m) % S_;
        uint64_t w = D_[idx].load(std::memory_order_seq_cst);
        st.dir_sc_probes++;

        if (DirWord::is_offer(w)) {
          if (cfg_.variant != Variant::Retention) {
            visit_offer(idx, lease_t, st);
          }
          continue;
        }
        if (!DirWord::is_free(w)) continue;
        uint32_t j = DirWord::free_slot(w);
        if (j == x) continue;

        // Try to claim D[idx] -> BUSY
        uint64_t expected_free = w;
        if (!D_[idx].compare_exchange_strong(expected_free, DirWord::pack_busy(),
                                             std::memory_order_seq_cst,
                                             std::memory_order_seq_cst)) {
          continue;
        }

        // Combined pass: on first claim, run suffix relaxed hints
        if (!covered) {
          for (uint32_t k = m + 1; k < S_; ++k) {
            uint32_t sidx = (pass_cursor + k) % S_;
            uint64_t hint = D_[sidx].load(std::memory_order_relaxed);
            st.dir_rlx_hints++;
            if (DirWord::is_offer(hint)) {
              visit_offer(sidx, lease_t, st);
            }
          }
          covered = true;
        }

        // §7.1 / §7.1: SC fence G -> relaxed A (and H if nondesignated) -> SC fence J
        if (!cfg_.unsafe_mutant) {
          std::atomic_thread_fence(std::memory_order_seq_cst);  // Fence G
          st.sc_fences++;
        }
        for (uint32_t u = 0; u < cfg_.P; ++u) {
          if (u == lease_t) continue;
          snap_A[u] = A_[u].load(std::memory_order_relaxed);
          st.ah_rlx_loads++;
          if (!designated) {
            snap_H[u] = H_[u].load(std::memory_order_relaxed);
            st.ah_rlx_loads++;
          }
        }
        if (!cfg_.unsafe_mutant) {
          std::atomic_thread_fence(std::memory_order_seq_cst);  // Fence J
          st.sc_fences++;
        }

        // Certification (Algorithm 3 lines 10-14):
        // PIN(j) rejects; KEEP/ARMED(j,c) excludes tag c; PREP/STAGED(j,.) requires cancellation CAS.
        bool rejected = false;
        uint64_t used_tags_mask = 0ULL;  // P-1 exclusions, so 64 candidates suffice when P <= 64
        for (uint32_t u = 0; u < cfg_.P; ++u) {
          if (u == lease_t) continue;
          uint64_t aw = snap_A[u];
          uint64_t ak = AnnWord::kind(aw);
          if (ak == AnnWord::KIND_PIN && AnnWord::slot(aw) == j) {
            rejected = true;
            break;
          }
          if ((ak == AnnWord::KIND_KEEP || ak == AnnWord::KIND_ARMED) &&
              AnnWord::slot(aw) == j) {
            uint32_t t_used = AnnWord::tag(aw);
            if (t_used < 64) used_tags_mask |= (1ULL << t_used);
          }
        }

        int chosen_tag = -1;
        if (!rejected) {
          for (uint32_t b = 0; b < std::min(64u,cfg_.T); ++b) {
            if ((used_tags_mask & (1ULL << b)) == 0ULL) {
              chosen_tag = static_cast<int>(b);
              break;
            }
          }
          if (chosen_tag < 0) rejected = true;
        }

        if (!rejected && !cfg_.unsafe_mutant) {
          for (uint32_t u = 0; u < cfg_.P; ++u) {
            if (u == lease_t) continue;
            uint64_t aw = snap_A[u];
            uint64_t ak = AnnWord::kind(aw);
            if ((ak == AnnWord::KIND_PREP || ak == AnnWord::KIND_STAGED) &&
                AnnWord::slot(aw) == j) {
              uint64_t exp_a = aw;
              if (!A_[u].compare_exchange_strong(exp_a, AnnWord::pack_canceled(),
                                                 std::memory_order_seq_cst,
                                                 std::memory_order_seq_cst)) {
                rejected = true;
                break;
              }
            }
          }
        }

        if (rejected) {
          // Reject candidate: restore FREE(j)
          D_[idx].store(DirWord::pack_free(j), std::memory_order_seq_cst);
          if (!designated) {
            uint64_t myA = A_[lease_t].load(std::memory_order_seq_cst);
            if (AnnWord::kind(myA) == AnnWord::KIND_CANCELED) break;
          }
          continue;
        }

        // Choose fresh helper label in [0, P] for nondesignated offer path
        uint32_t chosen_label = 0;
        if (!designated) {
          for (uint32_t cand = 0; cand <= cfg_.P; ++cand) {
            bool busy_lbl = false;
            for (uint32_t u = 0; u < cfg_.P; ++u) {
              if (u == lease_t) continue;
              uint64_t hw = snap_H[u];
              if (!HelperWord::is_empty(hw) &&
                  HelperWord::issuer(hw) == lease_t &&
                  HelperWord::label(hw) == cand) {
                busy_lbl = true;
                break;
              }
            }
            if (!busy_lbl) {
              chosen_label = cand;
              break;
            }
          }
        }

        // Write ordinary payload bytes into slot j (§7.2 copy-to-overwrite hb)
        copy_words(slot_ptr(j), priv_out.data(), cfg_.payload_bytes);

        if (designated) {
          // §4 Designated direct publication
          Comparison expected_root = h;
          uint64_t desired_root = ComparisonWord::pack(j, static_cast<uint32_t>(chosen_tag));
          if (roots_[q].compare_exchange_strong(expected_root, desired_root,
                                                std::memory_order_seq_cst,
                                                std::memory_order_seq_cst)) {
            // Success: discharge BUSY -> FREE(x)
            D_[idx].store(DirWord::pack_free(x), std::memory_order_seq_cst);
            if (!cfg_.unsafe_mutant) {
              A_[lease_t].store(AnnWord::pack_none(), std::memory_order_seq_cst);
            }
            committed = true;
            break;
          } else {
            // Failure: discharge BUSY -> FREE(j) and restart
            D_[idx].store(DirWord::pack_free(j), std::memory_order_seq_cst);
            if (!cfg_.unsafe_mutant) {
              A_[lease_t].store(AnnWord::pack_none(), std::memory_order_seq_cst);
            }
            break;
          }
        } else {
          // §4 Nondesignated compact offer publication
          // PREP -> STAGED
          uint64_t exp_prep = AnnWord::pack_prep(x, x_tag);
          if (!A_[lease_t].compare_exchange_strong(exp_prep, AnnWord::pack_staged(x, x_tag),
                                                   std::memory_order_seq_cst,
                                                   std::memory_order_seq_cst)) {
            // Canceled before staging: return FREE(j) directly
            D_[idx].store(DirWord::pack_free(j), std::memory_order_seq_cst);
            A_[lease_t].store(AnnWord::pack_none(), std::memory_order_seq_cst);
            break;
          }

          desc_q_[lease_t].store(q, std::memory_order_seq_cst);
          desc_h_[lease_t].store(h, std::memory_order_seq_cst);
          desc_j_[lease_t].store(ComparisonWord::pack(j, static_cast<uint32_t>(chosen_tag)),
                                 std::memory_order_seq_cst);

          // Post OFFER(lease_t, chosen_label) into D[idx]
          uint64_t offer_w = DirWord::pack_offer(lease_t, chosen_label);
          D_[idx].store(offer_w, std::memory_order_seq_cst);

#ifdef B2_SCHEDULE
          on_post(lease_t);
#endif
          // STAGED -> ARMED
          uint64_t exp_staged = AnnWord::pack_staged(x, x_tag);
          bool armed = A_[lease_t].compare_exchange_strong(exp_staged, AnnWord::pack_armed(x, x_tag),
                                                           std::memory_order_seq_cst,
                                                           std::memory_order_seq_cst);
          bool root_ok = false;
          if (armed) {
            Comparison exp_root = h;
            uint64_t des_root = ComparisonWord::pack(j, static_cast<uint32_t>(chosen_tag));
            root_ok = roots_[q].compare_exchange_strong(exp_root, des_root,
                                                        std::memory_order_seq_cst,
                                                        std::memory_order_seq_cst);
          }

          // Settle our own offer if not already settled by a helper (issuer-only contract:
          // only the issuer ever executes the publishing root CAS, so root_ok is exact).
          uint64_t exp_offer = offer_w;
          uint32_t ret_slot = root_ok ? x : j;
          D_[idx].compare_exchange_strong(exp_offer, DirWord::pack_free(ret_slot),
                                          std::memory_order_seq_cst,
                                          std::memory_order_seq_cst);
          A_[lease_t].store(AnnWord::pack_none(), std::memory_order_seq_cst);
          if (root_ok) {
            committed = true;
          }
          break;
        }
      }

      if (committed) {
st.published = true; return st;
      }

      // Pass exhausted or failed CAS: clear A[lease_t] and retry
      if (!cfg_.unsafe_mutant) {
        A_[lease_t].store(AnnWord::pack_none(), std::memory_order_seq_cst);
      }
      st.retries++;
      pass_cursor = (pass_cursor + 1) % S_;
    }
    return st;
  }

  // Verify quiescent slot conservation: live roots + FREE(j) entries are a bijection on [0, M)
  bool verify_slot_conservation() const {
    for (unsigned t=0; t<cfg_.P; ++t)
      if (A_[t].load()!=AnnWord::pack_none() || !HelperWord::is_empty(H_[t].load())) return false;
    Buffer<uint32_t> seen(M_, 0);
    for (uint32_t q = 0; q < cfg_.R; ++q) {
      uint32_t s = ComparisonWord::slot(roots_[q].load(std::memory_order_seq_cst));
      if (s >= M_) return false;
      seen[s]++;
    }
    for (uint32_t i = 0; i < S_; ++i) {
      uint64_t w = D_[i].load(std::memory_order_seq_cst);
      if (!DirWord::is_free(w)) return false;
      uint32_t s = DirWord::free_slot(w);
      if (s >= M_) return false;
      seen[s]++;
    }
    for (uint32_t s = 0; s < M_; ++s) {
      if (seen[s] != 1) return false;
    }
    return true;
  }

 public:
  uint64_t* slot_ptr(uint32_t slot) noexcept {
    return payload_.data() + static_cast<size_t>(slot) * nwords_;
  }
  const uint64_t* slot_ptr(uint32_t slot) const noexcept {
    return payload_.data() + static_cast<size_t>(slot) * nwords_;
  }

  // §4 Bounded helper visit on D[idx]
  void visit_offer(uint32_t idx, uint32_t helper_t, OpStats& st) {
    st.visits++;
    uint64_t w = D_[idx].load(std::memory_order_seq_cst);
    if (!DirWord::is_offer(w)) return;

    uint32_t issuer = DirWord::offer_issuer(w);
    uint32_t label = DirWord::offer_label(w);
    if (issuer == helper_t || issuer >= cfg_.P) return;

    // Publish helper identity H[helper_t] = (issuer, label)
    H_[helper_t].store(HelperWord::pack_active(issuer, label), std::memory_order_seq_cst);

    // Re-check D[idx] still holds the exact same offer
    if (D_[idx].load(std::memory_order_seq_cst) != w) {
      H_[helper_t].store(HelperWord::pack_empty(), std::memory_order_seq_cst);
      return;
    }

    // Read descriptor fields
    uint32_t dq = static_cast<uint32_t>(desc_q_[issuer].load(std::memory_order_seq_cst));
    uint64_t dh = desc_h_[issuer].load(std::memory_order_seq_cst);
    uint64_t dj_word = desc_j_[issuer].load(std::memory_order_seq_cst);
    uint32_t dx = ComparisonWord::slot(dh);
    uint32_t dj = ComparisonWord::slot(dj_word);

    // Re-check offer still live
    if (D_[idx].load(std::memory_order_seq_cst) != w) {
      H_[helper_t].store(HelperWord::pack_empty(), std::memory_order_seq_cst);
      return;
    }

    // Algorithm 2 uses passive settlement. The historical benchmark also tries cancellation.
    // Check root state & announcement strictly per Lemma 5 (Exact settlement):
    //   1. cur_r.slot == dj          -> offer installed; settle FREE(dx)
    //   2. cur_r != dh               -> source displaced before install; settle FREE(dj)
    //   3. cur_r == dh               -> if already CANCELED, settle FREE(dj);
    //                                   if ARMED, leave unsettled for issuer!
    uint64_t cur_r = roots_[dq].load(std::memory_order_seq_cst);
    if (ComparisonWord::slot(cur_r) == dj) {
      uint64_t exp_w = w;
      if (D_[idx].compare_exchange_strong(exp_w, DirWord::pack_free(dx),
                                          std::memory_order_seq_cst,
                                          std::memory_order_seq_cst)) {
        st.helper_commits++;
      }
    } else if (cur_r != dh) {
      uint64_t exp_w = w;
      D_[idx].compare_exchange_strong(exp_w, DirWord::pack_free(dj),
                                      std::memory_order_seq_cst,
                                      std::memory_order_seq_cst);
    } else {
#ifdef B2_EAGER_NEGATIVE_CONTROL
      uint64_t exp_staged = AnnWord::pack_staged(dx, ComparisonWord::tag(dh));
      A_[issuer].compare_exchange_strong(exp_staged, AnnWord::pack_canceled(),
                                         std::memory_order_seq_cst,
                                         std::memory_order_seq_cst);
#endif
      if (AnnWord::kind(A_[issuer].load(std::memory_order_seq_cst)) == AnnWord::KIND_CANCELED) {
        uint64_t exp_w = w;
        D_[idx].compare_exchange_strong(exp_w, DirWord::pack_free(dj),
                                        std::memory_order_seq_cst,
                                        std::memory_order_seq_cst);
      }
    }

    H_[helper_t].store(HelperWord::pack_empty(), std::memory_order_seq_cst);
  }

  const Config& cfg_;
  MemoryBudget budget_;
  uint32_t M_;
  uint32_t S_;
  size_t nwords_;

  Buffer<std::atomic<Comparison>> roots_;
  Buffer<std::atomic<uint64_t>> D_;
  Buffer<std::atomic<uint64_t>> A_;
  Buffer<std::atomic<uint64_t>> H_;
  Buffer<std::atomic<uint64_t>> desc_q_;
  Buffer<std::atomic<uint64_t>> desc_h_;
  Buffer<std::atomic<uint64_t>> desc_j_;
  Buffer<std::atomic<uint64_t>> owner_;
  Buffer<uint64_t> payload_;
};

}  // namespace b2
