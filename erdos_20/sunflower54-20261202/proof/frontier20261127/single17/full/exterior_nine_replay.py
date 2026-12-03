"""Second source and literal deficit vectors for the case of a non-neighbor of degree nine."""
from collections import Counter
from itertools import combinations,product,permutations
from pathlib import Path
D=Path(__file__).resolve().parent;past=D.parents[2]/'frontier20261120_push'
def sets(l):return [frozenset(i for i in range(z.bit_length()) if z>>i&1) for z in map(int,l.split())]
def nine():
    accepted=[];tally=Counter()
    for l in (past/'density/all_low_9.txt').read_text().splitlines():
        F=sets(l);w=[sum(len(t&s) for s in F if t!=s) for t in F]
        if max(w)>5 or any(all(a&b for a,b in combinations(U,2)) for U in combinations(F,8)):continue
        tally['weight and no eight']+=1
        sites=sorted(set.union(*map(set,F)));cap=[min(4,*(5-h for t,h in zip(F,w) if x in t)) for x in sites]
        rest=5*(16-len(sites))
        if sum(cap)+rest<26:continue
        tally['simple maximum']+=1
        maxsum=0
        for z in product(*(range(k+1) for k in cap)):
            if all(sum(z[j] for j,v in enumerate(sites) if v in t)<=5-h for t,h in zip(F,w)):
                maxsum=max(maxsum,sum(z))
        print('physical masks',l,'support',len(sites),'maximum total deficit outside p,q',maxsum+rest,flush=True)
        if maxsum+rest>=26:accepted.append((F,w))
    assert len(accepted)==1;print('stages',dict(tally),'one survivor after row deficits')
    return accepted[0]
def joint(F,w):
    marked=[r for r,z in zip(F,w) if z==5]
    role_tables={}
    high=[]
    for l in (past/'next/rank3/eligible_14.txt').read_text().splitlines():
        K=sets(l)
        if not any(all(u&v for u,v in combinations(G,2)) for G in combinations(K,9)):high.append(K)
    for a in set.union(*map(set,marked)):
        target=[t-{a} for t in F if a in t];local=[r for r in marked if a in r]
        labels=sorted(set.union(*map(set,target)));freq=set()
        for K in high:
            for q in set.union(*map(set,K)):
                fixed=[t-{q} for t in K if q in t]
                if len(fixed)!=len(target):continue
                support=set.union(*map(set,fixed))
                if len(labels)!=len(support):continue
                for per in permutations(support):
                    m=dict(zip(labels,per))
                    if {frozenset(m[x] for x in e) for e in target}!=set(fixed):continue
                    others=[r for r in K if q not in r];obs=[]
                    for R in local:
                        u,v=sorted(R-{a});b,c=m[u],m[v]
                        if any({b,c}<=r for r in others):break
                        h=sum(b in r for r in others);k=sum(c in r for r in others)
                        if not (1<=h<=3 and 1<=k<=3 and 1<=7-h-k<=3):break
                        obs.append((h,k))
                    else:freq.add(tuple(obs))
        role_tables[a]=freq
        print('site',a,'saturated triples',len(local),'permitted frequency tuples',len(freq),flush=True)
        if not freq:print('no physical high link at a forced site',a);return
    # Ensure the same true fiber size is counted at both endpoints.
    opts=[list(v for v in product(range(1,4),repeat=3) if sum(v)==7) for r in marked]
    def fits(rows):
        uses={a:[] for a in role_tables}
        for R,z in zip(marked,rows):
            pairs=dict(zip(combinations(sorted(R),2),z))
            singles=[sum(not(f&R) for f in F)]
            for a in R:
                vals=tuple(pairs[tuple(sorted((a,b)))] for b in sorted(R-{a}));uses[a].append(vals)
                singles.append(14-sum(a in f for f in F)-sum(vals))
            if any(v<0 or v>8 for v in singles) or sum(v>=8 for v in singles)>1:return False
        return all(tuple(freq) in role_tables[a] for a,freq in uses.items())
    total=sum(fits(rows) for rows in product(*opts));print('joint assignments',total);assert not total
if __name__=='__main__':joint(*nine())
