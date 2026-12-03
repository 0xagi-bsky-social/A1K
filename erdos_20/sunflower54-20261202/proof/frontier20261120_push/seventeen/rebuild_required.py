"""Check the 221 necessary signatures by an independent gluing on exactly seventeen labels."""
from max18_roots import *
from glue import call,CDLL,POINTER,c_int
from itertools import product,permutations
def main():
    chosen={tuple(map(tuple,r)) for r in json.loads((P/'partner18_pointed.json').read_text())}
    lookup={}
    for row in chosen:
        for ordered in set(permutations(row)):
            lookup.setdefault(tuple(t[1:] for t in ordered),set()).add(tuple(t[0] for t in ordered))
    expected=set()
    # Generate even the marked-degree templates afresh, without reading the historical 18-site row table.
    for h in product(range(2),repeat=4):
        for e in product(range(4),repeat=6):
            if 1+sum(h)+sum(e)!=13:continue
            s=tuple(tuple(sorted(4*h[j]+e[E.index(tuple(sorted((i,j))))] for j in range(4) if i!=j)) for i in range(4))
            for ds in lookup.get(s,()):
                a=(h,e,ds)
                canonical=min((tuple(h[q] for q in perm),tuple(e[E.index(tuple(sorted((perm[i],perm[j]))))] for i,j in E),tuple(ds[q] for q in perm)) for perm in permutations(range(4)))
                if a==canonical:expected.add(a)
    rows=root_list();literal=defaultdict(set)
    for _,_,h,e,d,col in rows:literal[tuple(h),tuple(e),tuple(d)].add(tuple(col))
    total=count=0
    with TemporaryDirectory() as tmp:
        so=Path(tmp)/'glue.so'
        run(['c++','-O3','-std=c++20','-fPIC','-shared',P/'glue.cpp','-o',so],check=True)
        lib=CDLL(str(so));lib.contents.restype=POINTER(c_int)
        # The reference table uses the first lexicographic h/e orbit and then the minimum degree order.
        for h,e,d in sorted(expected):
            vals=call(lib,h,e,d,17);orbits=set()
            for col in vals:
                orbits.add(min(tuple(sorted(move(t,m) for t in col)) for m in maps(h,e,d)))
            assert orbits==literal.pop((h,e,d),set()),(h,e,d,len(orbits))
            total+=len(vals);count+=len(orbits)
    assert not literal and count==293
    print('necessary signatures',len(chosen),'canonical templates',len(expected),'labeled exterior multisets',total,'marked orbits',count,flush=True)
if __name__=='__main__':
    from collections import defaultdict
    main()
