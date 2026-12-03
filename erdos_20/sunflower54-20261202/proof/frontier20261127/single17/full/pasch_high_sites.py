"""Enumerate the 14-links at a site of the forced Pasch among the rows through q."""
from pathlib import Path
from collections import Counter
from itertools import permutations,product
from outer_hull import eight
def intersecting_nine(F):
    adj=[sum(1<<i for i,r in enumerate(F) if r!=t and r&t) for t in F]
    def go(m,k):
        if k==0:return True
        while m.bit_count()>=k:
            v=m&-m;m-=v
            if go(m&adj[v.bit_length()-1],k-1):return True
        return False
    return go((1<<len(F))-1,9)
def main():
    H=Path(__file__).resolve().parent;profiles=Counter();count=Counter();joint=set()
    for line in (H.parents[1]/'single18/complete_through15.txt').read_text().splitlines():
        d,*F=map(int,line.split())
        if d!=14 or intersecting_nine(F):continue
        count['physical']+=1
        for q in range(max(F).bit_length()):
            old=[r^(1<<q) for r in F if r>>q&1]
            if len(old)!=2 or old[0]&old[1]:continue
            count['two disjoint pairs']+=1
            new=[r for r in F if not r>>q&1]
            if any(r&s==s for s in old for r in new):continue
            E=[[i for i in range(s.bit_length()) if s>>i&1] for s in old]
            use=[sum(r>>i&1 for r in new) for e in E for i in e]
            if any(z not in (2,3) for z in use) or sum(use[:2])<5 or sum(use[2:])<5:continue
            key=tuple(sorted([tuple(sorted(use[:2])),tuple(sorted(use[2:]))]))
            count['admitted centered links']+=1;profiles[key]+=1
            for s,t in (E,E[::-1]):
                for s0 in permutations(s):
                    for t0 in permutations(t):
                        V=(*s0,*t0);P=tuple(sum(r>>i&1 for r in new) for i in V)
                        traces=tuple(sum(1<<j for j,i in enumerate(V) if r>>i&1) for r in new)
                        joint.add((P,tuple(sorted(traces))))
    print(dict(count),'shape profile',dict(profiles),'oriented neighborhoods',len(joint),flush=True)
    (H/'pasch_high_sites.data').write_text(''.join(' '.join(map(str,(*p,*t)))+'\n' for p,t in sorted(joint)))
if __name__=='__main__':main()
