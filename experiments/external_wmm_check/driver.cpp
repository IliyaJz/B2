#include "bounded.hpp"
using namespace b2;
extern "C" int __VERIFIER_thread_create(const void*, void* (*)(void*), void*);
extern "C" void* __VERIFIER_thread_join(long);
B2Runtime *runtime;
unsigned committed[2];

void* worker(void* arg) {
  unsigned tid = (unsigned)(uintptr_t)arg;
  Buffer<uint64_t> copy, output, scan, helpers;
  if (tid == 1) {
    uint64_t seq = 0;
    if (runtime->read_root(tid, 0, copy, seq)) assert(seq >= 1 && seq <= 3);
  }
  for (unsigned op=0; op < (tid == 0 ? FIRST_OPS : 1); ++op) {
    auto stats = runtime->transform_root(tid, 0, (1u - tid) < DESIGNATED, 0, tid,
                                       copy, output, scan, helpers);
    assert(!stats.torn_read);
    committed[tid] += stats.published;
  }
  return nullptr;
}

int main() {
  Config config;
  config.P = 2;
  config.variant = Variant::POLICY;
  config.T = TAGS;
  config.d = DESIGNATED;
  config.payload_bytes = 64;
  B2Runtime pool(config);
  runtime = &pool;
  assert(pool.M() == (DESIGNATED && TAGS == 1 ? 4 : 3));
  int first = __VERIFIER_thread_create(nullptr, worker, nullptr);
  int second = __VERIFIER_thread_create(nullptr, worker, (void*)1);
  __VERIFIER_thread_join(first);
  __VERIFIER_thread_join(second);
  assert(pool.verify_slot_conservation());
  for (unsigned i=0;i<2;++i) {
    assert(pool.A_[i].load() == AnnWord::pack_none());
    assert(pool.H_[i].load() == HelperWord::pack_empty());
  }
  uint64_t seq = 0;
  Buffer<uint64_t> copy;
  assert(pool.read_root(0, 0, copy, seq));
  assert(seq == 1 + committed[0] + committed[1]);
}
