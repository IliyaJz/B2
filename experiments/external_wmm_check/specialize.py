"""Bound retries and replace heap storage and timing for LLVM interpretation."""
from pathlib import Path
import re
src = Path('../../B2-Stage-2D/cpp/b2_protocol.hpp').read_text()
src = src.replace('#pragma once','').replace('#include <random>', '')
src = src.replace('namespace b2 {', """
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
namespace b2 {
""")
src = src.replace('std::vector<', 'Buffer<').replace(' private:', ' public:')
src = src.replace('    auto t0 = std::chrono::steady_clock::now();', '')
src = re.sub(r'if \(stall_us > 0\) \{.*?\}', '', src, flags=re.S)
src = re.sub(r'#ifndef B2_NO_OP_CLOCK\s+auto t1 = std::chrono.*?return st;', 'st.published = true; return st;', src, flags=re.S)
src = src.replace('struct OpStats {','struct OpStats {\n  bool published = false;')
src = src.replace('while (true) {', 'for (unsigned attempt=0; attempt<1; ++attempt) {')
src = src.replace('  }\n\n  // Transform root', '    return false;\n  }\n\n  // Transform root')
src = src.replace('  }\n\n  // Verify quiescent', '    return st;\n  }\n\n  // Verify quiescent')
src = src.replace('std::memcpy(', 'copy_words(')
src = src.replace('namespace b2 {', '''void copy_words(uint64_t* dst, const uint64_t* src, size_t bytes) {
  for(size_t i=0;i<bytes/8;++i) dst[i]=src[i];
}
namespace b2 {''')
assert src.count('attempt<1') == 2 and src.count('st.published') == 1
src = src.replace("  Config cfg_;", "  const Config& cfg_;")
src = src.replace('return PayloadCodec::verify(priv_buf.data(), nwords_, q, out_seq);',
                  'assert(PayloadCodec::verify(priv_buf.data(), nwords_, q, out_seq)); return true;')
Path('bounded.hpp').write_text(src)
