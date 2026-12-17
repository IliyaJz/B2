# GenMC 0.12 cannot interpret the eight-byte atomic constructor memset.
import re, sys
from pathlib import Path
p = Path(sys.argv[1])
def zero(m):
    value = m[1]
    return f"  %word{value} = bitcast i8* %{value} to i64*\n  store i64 0, i64* %word{value}, align 8"
ir = re.sub(r"  call void @llvm.memset.p0i8.i64\(i8\* align 8 %(\d+), i8 0, i64 8, i1 false\).*", zero, p.read_text())
assert not re.search(r"call void @llvm.mem", ir)
p.write_text(ir)
