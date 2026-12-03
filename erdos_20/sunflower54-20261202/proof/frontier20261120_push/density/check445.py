"""Integer replay for the sharpened sixteen-site disjointness edge floor."""
from itertools import combinations,combinations_with_replacement
from collections import Counter,defaultdict
from check442 import ROOT,shape,edges
import json

def main():
    cert=json.loads((ROOT/'no20_recip16_prices.json').read_text())
    relevant={d for _,ns,_,_ in cert for d,n in enumerate(ns,6) if n}
    U={};atoms=defaultdict(set);colors=defaultdict(set)
    for d in range(7,17):
        U[d]=0
        file=ROOT/f'all_low_{d}.txt' if d<=9 else ROOT.parent/'stars'/f'eligible_{d}.txt'
        for line in file.read_text().splitlines():
            f=tuple(map(int,line.split()))
            if max(f).bit_length()>15:continue
            counts=Counter((a&b).bit_count() for a,b in combinations(f,2))
            if d==9 and not counts[0] or d==16 and counts[0]==48:continue
            W=3*d*d+6*counts[0]-2*counts[2];U[d]=max(U[d],W)
            if d in relevant:
                hs=tuple(sorted(shape(a^(1<<j) for a in f if a>>j&1) for j in range(15)))
                atoms[d].add((W,hs));colors[d].update(hs)
    profiles=[]
    def visit(d,n,s,part):
        if d==17:
            if n==s==0:profiles.append(tuple(part))
            return
        for j in range(min(n,1 if d==16 else n)+1):
            if (d+1)*(n-j)<=s-j*d<=16*(n-j):visit(d+1,n-j,s-j*d,part+[j])
    visit(7,16,228,[0]);covered=set();result=[]
    for raw,ns,expected,(signed,terms) in cert:
        assert signed==[0,0] and all(p%10000==0 for _,_,p in terms)
        covered.add(tuple(ns));price=defaultdict(int,{(d,h):p//10000 for d,h,p in terms})
        counts={d:n for d,n in enumerate(ns,6) if n}
        pairs={}
        for d,e in combinations_with_replacement(counts,2):
            count=counts[d]*(counts[d]-1)//2 if d==e else counts[d]*counts[e]
            if count:pairs[d,e]=[h for h in colors[d]&colors[e] if not h or d+e-edges(h)>=19]
        upper=0
        for d,n in counts.items():
            # Test the 15 neighbor places by Hall's condition, independently
            # enumerating every subset of the at most four available degrees.
            options=[]
            for w,hs in atoms[d]:
                permitted=[{e for e in counts if h in pairs.get(tuple(sorted((d,e))),())} for h in hs]
                ds=list(counts);valid=True
                for subset in range(1<<len(ds)):
                    S={ds[j] for j in range(len(ds)) if subset>>j&1}
                    if sum(A<=S for A in permitted)>sum(counts[t]-(t==d) for t in S):
                        valid=False;break
                if valid:options.append(w-sum(price[d,h] for h in hs))
            upper+=n*max(options)
        for (d,e),hs in pairs.items():
            count=counts[d]*(counts[d]-1)//2 if d==e else counts[d]*counts[e]
            upper+=count*max(price[d,h]+price[e,h] for h in hs)
        assert upper*10000==expected;result.append(upper)
    default=max(sum(n[d-6]*U[d] for d in U) for n in profiles if n not in covered)
    assert len(profiles)==159 and max(default,*result)==14503
    assert 14503<19836-12*444
    print('degree inventories',len(profiles),'unpriced maximum',default,'two exact highs',result,
          'global W at most 14503, disjoint edges at least 445')
if __name__=='__main__':main()
