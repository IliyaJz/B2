#include "b2_protocol.hpp"

#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>

using namespace b2;

int main() {
  std::cout << "=== B2 Stage 2D: Atomic Word Packing & Memory Budget Verification ===\n";
  std::cout << "sizeof(std::atomic<uint64_t>) = " << sizeof(std::atomic<uint64_t>) << " bytes\n";
  std::cout << "is_always_lock_free(uint64_t) = "
            << (std::atomic<uint64_t>::is_always_lock_free ? "true" : "false") << "\n";

  // 1. Round-trip bit-packing checks
  {
    uint64_t rw = RootWord::pack(12345, 6789);
    assert(RootWord::slot(rw) == 12345);
    assert(RootWord::tag(rw) == 6789);

    uint64_t df = DirWord::pack_free(999);
    assert(DirWord::is_free(df) && DirWord::free_slot(df) == 999);

    uint64_t db = DirWord::pack_busy();
    assert(DirWord::is_busy(db) && !DirWord::is_free(db) && !DirWord::is_offer(db));

    uint64_t dof = DirWord::pack_offer(42, 77);
    assert(DirWord::is_offer(dof) && DirWord::offer_issuer(dof) == 42 && DirWord::offer_label(dof) == 77);

    uint64_t ap = AnnWord::pack_pin(31);
    assert(AnnWord::kind(ap) == AnnWord::KIND_PIN && AnnWord::slot(ap) == 31);

    uint64_t aa = AnnWord::pack_armed(500, 12);
    assert(AnnWord::kind(aa) == AnnWord::KIND_ARMED && AnnWord::slot(aa) == 500 && AnnWord::tag(aa) == 12);

    uint64_t he = HelperWord::pack_empty();
    assert(HelperWord::is_empty(he));

    uint64_t ha = HelperWord::pack_active(19, 20);
    assert(!HelperWord::is_empty(ha) && HelperWord::issuer(ha) == 19 && HelperWord::label(ha) == 20);
  }
  std::cout << "Round-trip 64-bit word packing checks: PASS\n\n";

  // 2. Verify §5 capacity formula deductions (R=2, f=6, T=2, d in {0,2,4,6})
  assert(compute_capacity(Variant::CompactOffer, 2, 6, 2, 0) == 9);
  assert(compute_capacity(Variant::CompactOffer, 2, 6, 2, 2) == 10);
  assert(compute_capacity(Variant::CompactOffer, 2, 6, 2, 4) == 11);
  assert(compute_capacity(Variant::CompactOffer, 2, 6, 2, 6) == 12);
  assert(compute_capacity(Variant::Retention,    2, 6, 2, 0) == 12);
  std::cout << "capacity deductions (R=2,f=6,T=2): 9, 10, 11, 12 — PASS\n\n";

  // 3. Print documented memory budget comparison across payload widths (§9.1)
  std::cout << "Memory Budget Comparison (R=2, f=6, T=1, d=0 vs retention, P=8):\n";
  std::cout << std::left << std::setw(22) << "Variant"
            << std::setw(10) << "PayloadB"
            << std::setw(6)  << "M"
            << std::setw(10) << "MetaWords"
            << std::setw(12) << "PayloadTot"
            << std::setw(10) << "MetaTot"
            << std::setw(12) << "PrivTot"
            << std::setw(12) << "GrandTotal" << "\n";

  for (uint32_t L : {64U, 256U, 1024U, 4096U}) {
    for (Variant v : {Variant::Retention, Variant::CompactOffer, Variant::CombinedAppendixA}) {
      Config c;
      c.variant = v;
      c.R = 2; c.f = 6; c.T = 1; c.d = 0; c.P = 8; c.payload_bytes = L;
      MemoryBudget mb = compute_memory_budget(c);
      std::cout << std::left << std::setw(22) << variant_name(v)
                << std::setw(10) << L
                << std::setw(6)  << mb.M
                << std::setw(10) << mb.logical_meta_words
                << std::setw(12) << mb.payload_bytes_total
                << std::setw(10) << mb.metadata_bytes_total
                << std::setw(12) << mb.private_bytes_total
                << std::setw(12) << mb.grand_total_bytes << "\n";
    }
  }
  return 0;
}
