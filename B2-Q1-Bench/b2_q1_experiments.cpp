#include "b2_protocol.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace bench {

using Clock = std::chrono::steady_clock;

// External Baseline 1: Per-Root std::mutex (Blocking, In-Place R Slots)
// ============================================================================
class MutexBaseline {
 public:
  MutexBaseline(uint32_t R, uint32_t payload_bytes)
      : R_(R),
        payload_bytes_(payload_bytes),
        nwords_(payload_bytes / sizeof(uint64_t)),
        locks_(R),
        payload_(static_cast<size_t>(R) * (payload_bytes / sizeof(uint64_t)), 0ULL) {
    for (uint32_t q = 0; q < R_; ++q) {
      b2::PayloadCodec::encode(slot_ptr(q), nwords_, q, 1ULL, 0U);
    }
  }

  size_t shared_bytes() const noexcept {
    return static_cast<size_t>(R_) * payload_bytes_ + static_cast<size_t>(R_) * sizeof(std::mutex);
  }
  uint32_t slots() const noexcept { return R_; }

  bool read_root(uint32_t q, std::vector<uint64_t>& priv, uint64_t& out_seq) {
    priv.resize(nwords_);
    { std::lock_guard<std::mutex> lk(locks_[q]);
      std::memcpy(priv.data(), slot_ptr(q), payload_bytes_); }
    return b2::PayloadCodec::verify(priv.data(), nwords_, q, out_seq);
  }

  bool transform_root(uint32_t tid, uint32_t q, std::vector<uint64_t>& priv_copy,
                      std::vector<uint64_t>& priv_out) {
    priv_copy.resize(nwords_);
    priv_out.resize(nwords_);
    std::lock_guard<std::mutex> lk(locks_[q]);
    std::memcpy(priv_copy.data(), slot_ptr(q), payload_bytes_);
    uint64_t seq = 0;
    bool ok = b2::PayloadCodec::verify(priv_copy.data(), nwords_, q, seq);
    b2::PayloadCodec::encode(priv_out.data(), nwords_, q, seq + 1ULL, tid);
    std::memcpy(slot_ptr(q), priv_out.data(), payload_bytes_);
    return ok;
  }

 private:
  uint64_t* slot_ptr(uint32_t q) noexcept {
    return payload_.data() + static_cast<size_t>(q) * nwords_;
  }
  uint32_t R_;
  uint32_t payload_bytes_;
  size_t nwords_;
  std::vector<std::mutex> locks_;
  std::vector<uint64_t> payload_;
};

// ============================================================================
// External Baseline 2: Boehm C++20 Seqlock (Revocable Readers, In-Place R Slots)
// Multi-writer coordination via odd/even CAS on seq_ (blocking spin-CAS).
// Note: Uses atomic<uint64_t> payload words to remain C++20 data-race-free
// per Boehm (2012) "Can Seqlocks Get Along With Programming Language Memory Models?".
// ============================================================================
class SeqlockBaseline {
 public:
  SeqlockBaseline(uint32_t R, uint32_t payload_bytes)
      : R_(R),
        payload_bytes_(payload_bytes),
        nwords_(payload_bytes / sizeof(uint64_t)),
        seqs_(R),
        payload_(static_cast<size_t>(R) * (payload_bytes / sizeof(uint64_t))) {
    std::vector<uint64_t> tmp(nwords_, 0ULL);
    for (uint32_t q = 0; q < R_; ++q) {
      seqs_[q].store(0ULL, std::memory_order_relaxed);
      b2::PayloadCodec::encode(tmp.data(), nwords_, q, 1ULL, 0U);
      auto* dst = slot_ptr(q);
      for (size_t i = 0; i < nwords_; ++i) {
        dst[i].store(tmp[i], std::memory_order_relaxed);
      }
    }
    std::atomic_thread_fence(std::memory_order_seq_cst);
  }

  size_t shared_bytes() const noexcept {
    return static_cast<size_t>(R_) * payload_bytes_ + static_cast<size_t>(R_) * sizeof(uint64_t);
  }
  uint32_t slots() const noexcept { return R_; }

  bool read_root(uint32_t q, std::vector<uint64_t>& priv, uint64_t& out_seq) {
    priv.resize(nwords_);
    auto* src = slot_ptr(q);
    while (true) {
      uint64_t s0 = seqs_[q].load(std::memory_order_acquire);
      if (s0 & 1ULL) continue;
      for (size_t i = 0; i < nwords_; ++i) {
        priv[i] = src[i].load(std::memory_order_relaxed);
      }
      std::atomic_thread_fence(std::memory_order_acquire);
      uint64_t s1 = seqs_[q].load(std::memory_order_relaxed);
      if (s0 == s1) {
        return b2::PayloadCodec::verify(priv.data(), nwords_, q, out_seq);
      }
    }
  }

  bool transform_root(uint32_t tid, uint32_t q, std::vector<uint64_t>& priv_copy,
                      std::vector<uint64_t>& priv_out) {
    priv_copy.resize(nwords_);
    priv_out.resize(nwords_);
    auto* ptr = slot_ptr(q);
    // Acquire odd writer lock via CAS
    uint64_t s0 = seqs_[q].load(std::memory_order_relaxed);
    while (true) {
      if (s0 & 1ULL) {
        s0 = seqs_[q].load(std::memory_order_relaxed);
        continue;
      }
      if (seqs_[q].compare_exchange_weak(s0, s0 + 1ULL, std::memory_order_acquire,
                                         std::memory_order_relaxed)) {
        break;
      }
    }
    for (size_t i = 0; i < nwords_; ++i) {
      priv_copy[i] = ptr[i].load(std::memory_order_relaxed);
    }
    uint64_t seq = 0;
    bool ok = b2::PayloadCodec::verify(priv_copy.data(), nwords_, q, seq);
    b2::PayloadCodec::encode(priv_out.data(), nwords_, q, seq + 1ULL, tid);
    std::atomic_thread_fence(std::memory_order_release);
    for (size_t i = 0; i < nwords_; ++i) {
      ptr[i].store(priv_out[i], std::memory_order_relaxed);
    }
    seqs_[q].store(s0 + 2ULL, std::memory_order_release);
    return ok;
  }

 private:
  std::atomic<uint64_t>* slot_ptr(uint32_t q) noexcept {
    return payload_.data() + static_cast<size_t>(q) * nwords_;
  }
  uint32_t R_;
  uint32_t payload_bytes_;
  size_t nwords_;
  std::vector<std::atomic<uint64_t>> seqs_;
  std::vector<std::atomic<uint64_t>> payload_;
};

// ============================================================================
// External Baseline 3: Standard Hazard Pointers (Over-Provisioned Pool M = R + 2P)
// Lock-free direct root CAS with finite 32-bit tags (no scarce-tag reuse)
// and standard Michael (2004) hazard-pointer scan over a 2P free-slot pool.
// ============================================================================
class HazardPtrBaseline {
 public:
  HazardPtrBaseline(uint32_t R, uint32_t P, uint32_t payload_bytes)
      : R_(R),
        P_(P),
        M_(R + 2 * P),
        payload_bytes_(payload_bytes),
        nwords_(payload_bytes / sizeof(uint64_t)),
        roots_(R),
        hp_(P),
        slot_state_(M_),
        payload_(static_cast<size_t>(M_) * (payload_bytes / sizeof(uint64_t)), 0ULL) {
    for (uint32_t q = 0; q < R_; ++q) {
      roots_[q].store(b2::RootWord::pack(q, 0U), std::memory_order_relaxed);
      slot_state_[q].store(1U, std::memory_order_relaxed);  // 1 = live/in-use
      b2::PayloadCodec::encode(slot_ptr(q), nwords_, q, 1ULL, 0U);
    }
    for (uint32_t s = R_; s < M_; ++s) {
      slot_state_[s].store(0U, std::memory_order_relaxed);  // 0 = free
    }
    for (uint32_t t = 0; t < P_; ++t) {
      hp_[t].store(NONE_SLOT, std::memory_order_relaxed);
    }
    std::atomic_thread_fence(std::memory_order_seq_cst);
  }

  size_t shared_bytes() const noexcept {
    // Payload slots + roots + hp array + slot_state array
    return static_cast<size_t>(M_) * payload_bytes_ +
           (static_cast<size_t>(R_) + static_cast<size_t>(P_) + static_cast<size_t>(M_)) *
               sizeof(uint64_t);
  }
  uint32_t slots() const noexcept { return M_; }

  bool read_root(uint32_t tid, uint32_t q, std::vector<uint64_t>& priv, uint64_t& out_seq) {
    priv.resize(nwords_);
    while (true) {
      uint64_t h = roots_[q].load(std::memory_order_seq_cst);
      uint32_t x = b2::RootWord::slot(h);
      hp_[tid].store(x, std::memory_order_seq_cst);
      if (roots_[q].load(std::memory_order_seq_cst) == h) {
        std::memcpy(priv.data(), slot_ptr(x), payload_bytes_);
        hp_[tid].store(NONE_SLOT, std::memory_order_seq_cst);
        return b2::PayloadCodec::verify(priv.data(), nwords_, q, out_seq);
      }
    }
  }

  bool transform_root(uint32_t tid, uint32_t q, uint32_t& cursor,
                      std::vector<uint64_t>& priv_copy, std::vector<uint64_t>& priv_out) {
    priv_copy.resize(nwords_);
    priv_out.resize(nwords_);
    while (true) {
      uint64_t h = roots_[q].load(std::memory_order_seq_cst);
      uint32_t x = b2::RootWord::slot(h);
      uint32_t tag = b2::RootWord::tag(h);
      hp_[tid].store(x, std::memory_order_seq_cst);
      if (roots_[q].load(std::memory_order_seq_cst) != h) {
        continue;
      }
      std::memcpy(priv_copy.data(), slot_ptr(x), payload_bytes_);
      uint64_t seq = 0;
      bool ok = b2::PayloadCodec::verify(priv_copy.data(), nwords_, q, seq);
      if(!ok) std::abort();
      b2::PayloadCodec::encode(priv_out.data(), nwords_, q, seq + 1ULL, tid);

      // Acquire a free unpinned slot from the over-provisioned pool
      uint32_t j = NONE_SLOT;
      for (uint32_t step = 0; step < M_; ++step) {
        uint32_t cand = (cursor + step) % M_;
        uint64_t exp = 0U;
        if (slot_state_[cand].compare_exchange_strong(exp, 1U, std::memory_order_seq_cst)) {
          // Verify no thread holds a hazard pointer on cand
          bool pinned = false;
          for (uint32_t u = 0; u < P_; ++u) {
            if (hp_[u].load(std::memory_order_seq_cst) == cand) {
              pinned = true;
              break;
            }
          }
          if (!pinned) {
            j = cand;
            cursor = (cand + 1U) % M_;
            break;
          }
          slot_state_[cand].store(0U, std::memory_order_seq_cst);
        }
      }
      if (j == NONE_SLOT) {
        hp_[tid].store(NONE_SLOT, std::memory_order_seq_cst);
        continue;
      }

      std::memcpy(slot_ptr(j), priv_out.data(), payload_bytes_);
      uint64_t exp_root = h;
      uint64_t des_root = b2::RootWord::pack(j, tag + 1U);
      if (roots_[q].compare_exchange_strong(exp_root, des_root, std::memory_order_seq_cst)) {
        hp_[tid].store(NONE_SLOT, std::memory_order_seq_cst);
        slot_state_[x].store(0U, std::memory_order_seq_cst);
        return ok;
      } else {
        hp_[tid].store(NONE_SLOT, std::memory_order_seq_cst);
        slot_state_[j].store(0U, std::memory_order_seq_cst);
      }
    }
  }

 private:
 public:
  bool clean() const {
    std::vector<unsigned> live(M_);
    for(auto& h:hp_) if(h.load()!=NONE_SLOT) return false;
    for(auto& r:roots_) if(++live.at(b2::RootWord::slot(r.load()))!=1)return false;
    for(unsigned i=0;i<M_;i++) if(live[i]!=slot_state_[i].load()) return false;
    return true;
  }
 private:
  static constexpr uint32_t NONE_SLOT = 0xFFFFFFFFU;
  uint64_t* slot_ptr(uint32_t s) noexcept {
    return payload_.data() + static_cast<size_t>(s) * nwords_;
  }
  uint32_t R_;
  uint32_t P_;
  uint32_t M_;
  uint32_t payload_bytes_;
  size_t nwords_;
  std::vector<std::atomic<uint64_t>> roots_;
  std::vector<std::atomic<uint64_t>> hp_;
  std::vector<std::atomic<uint64_t>> slot_state_;
  std::vector<uint64_t> payload_;
};

// ============================================================================

} // namespace bench
