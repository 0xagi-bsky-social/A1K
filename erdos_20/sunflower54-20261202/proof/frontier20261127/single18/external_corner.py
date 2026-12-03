"""Exact whole point-link overlap signatures conditioned on one row and the ordinary sites it meets."""
from pathlib import Path
from functools import cache
from itertools import permutations
from collections import Counter
H=Path(__file__).resolve().parent
@cache
def profiles(text):
    from flag_facets import has_eight
    bags=[set() for _ in range(4)];raw=set()
    for l in text.splitlines():
        d,*f=map(int,l.split())
        if d>14 or (d>=8 and has_eight(tuple(f))):continue
        for r in f:
            labels=[q for q in range(r.bit_length()) if r>>q&1];assert len(labels)==3
            local=Counter(r&u for u in f if u!=r)
            subset=[sum(1<<q for i,q in enumerate(labels) if z>>i&1) for z in range(7)]
            raw.add(tuple(local[z] for z in subset))
    for v in raw:
        for named in permutations(range(3)):
            for j in (1,2,3):
                near=sum(1<<q for q in named[:j]);profile=Counter()
                for s,n in enumerate(v):
                    if n:
                        c=sum(1<<i for i,q in enumerate(named[:j]) if s>>q&1)+8*(s&~near).bit_count()
                        profile[c]+=n
                bags[j].add(tuple(sorted(profile.items())))
    return bags
def add(blocks,relevant,units,ix,profiles_by_root,input_data):
    B=profiles(input_data());out=[]
    for r in relevant:
        j=r.bit_count();k=4-j
        if not(1<=j<=3):continue
        scale=k*units[r];slots={-1:Counter({ix[r]:scale})};named=[q for q in range(r.bit_length()) if r>>q&1];domains=B[j]
        for u,opts in profiles_by_root[r].items():
            nr=sum(1<<i for i,q in enumerate(named) if u>>q&1)
            for h,z,w in opts:
                if h:slots.setdefault(nr+8*(h-1),Counter())[z]+=w*h
        categories=sorted(set(slots)|{s for v in domains for s,_ in v});idx={z:i for i,z in enumerate(categories)}
        pats=[()]+[tuple([ (idx[-1],scale) ]+[(idx[q],v*scale) for q,v in row]) for row in sorted(domains)]
        blocks.append(([tuple(sorted(slots.get(q,{}).items())) for q in categories],pats));out.append((len(categories),len(pats)))
    return out
if __name__=='__main__':
    from nine_nine import modules
    import sys
    a,b=modules('--check' in sys.argv,True,1)
    print([(j,len(v)) for j,v in enumerate(profiles(a.input_data()))],flush=True)
