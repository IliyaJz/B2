"""Enumerate all legal allocator replies to the two-phase schedule.
One active root, removing idle roots and the f-d pinned slots of the mixed reduction.
No quotient by slot symmetry. Reader releases may alter allocator history: every
legal response is allowed again at the next node. No implementation is assumed.
"""
from functools import lru_cache
from itertools import product
import csv,sys

def explore(a,t,k):
    # outside slots 0..a, inside slots a+1..a+k
    slots=range(a+1+k)
    edges=0
    leaves=0
    @lru_cache(None)
    def visit(cur,tag0,res,bad,pins):
        nonlocal edges,leaves
        i=len(res)
        assert len(bad)==i and i+len(pins)<=a
        assert cur not in res|pins
        assert all(x<=a for x in res) and all(x>a for x,b in bad)
        def moves(block):
            return [(x,b) for x,b in product(slots,range(t))
                    if x!=cur and x not in block and (x,b) not in bad]
        if cur<=a:
            # Phase one. Drop all temporary pins upon entry.
            p=pins|{cur} if i+len(pins)<a else pins
            replies=moves(res|p)
            if not replies: leaves+=1
            for x,b in replies:
                edges+=1
                visit(x,b,res,bad,p if x<=a else frozenset())
        else:
            # Include every possible current tag because the schedule can
            # start here after any preceding choice of tag.
            tags=[b for b in range(t) if (cur,b) not in bad]
            assert tag0 in tags and i<k*t
            available=sum(any((x,b) not in bad for b in range(t))
                          for x in slots if x>a)
            assert len(pins)<available<=a-i
            p=pins|{cur} if len(pins)+1<available else pins
            assert len(p)+i+1<=a
            replies=moves(res|p)
            if not replies: leaves+=1
            for x,b in replies:
                edges+=1
                if x>a:
                    visit(x,b,res,bad,p)
                else:
                    # Probe parks. Pins released before mover runs.
                    r=res|{x}
                    for tag in (tag0,):
                        guards=bad|{(cur,tag)}
                        choices=moves(r)
                        if not choices: leaves+=1
                        for y,c in choices:
                            edges+=1
                            visit(y,c,r,guards,frozenset())
    z=frozenset()
    for x,b in product(slots,range(t)): visit(x,b,z,z,z)
    assert leaves>0
    return visit.cache_info().currsize,edges,leaves

out=csv.writer(sys.stdout)
out.writerow('a T k states replies blocked'.split())
for a in range(1,6):
    for t in range(1,a+1):
        for k in range(1,a//t+1):
            out.writerow([a,t,k,*explore(a,t,k)])
