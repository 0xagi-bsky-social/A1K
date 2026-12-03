"""Existence of a legal outsider for a partial doubled six-point system, over all colorings."""
from itertools import combinations
from pathlib import Path
from functools import lru_cache
def bits(x):return [i for i in range(x.bit_length()) if x&(1<<i)]
def cyc(i):return 1<<(i%5)
p=32;W=63
edges=[cyc(i)|cyc(i+1) for i in range(5)]
covers=[31^(cyc(i)|cyc(i+2)) for i in range(5)]
P=[p|x for x in edges]+covers
assert len(set(P))==10 and all(a&b for a,b in combinations(P,2))
def sf(a,b,x):return a&b==b&x==a&x
def possible(L,chosen,cores,multiplicity,special,colors=7):
    c=((1<<chosen)-1)<<6;x=L|c
    domains=[]
    for t,n in zip(cores,multiplicity):
        vals=[]
        for palette in combinations(range(colors),n):
            rows=tuple(t|(1<<(6+i)) for i in palette)
            if any(sf(a,b,x) for a,b in combinations((*special,*rows),2)):continue
            vals.append(rows)
        if not vals:return False
        domains.append(vals)
    restrictions={}
    for i,j in combinations(range(len(cores)),2):
        if not sf(cores[i],cores[j],L):continue
        for a,b in ((i,j),(j,i)):
            restrictions[a,b]=[sum(1<<k for k,other in enumerate(domains[b])
                if not any(sf(h,t,x) for h in rows for t in other)) for rows in domains[a]]
    def dfs(state):
        while True:
            changed=False
            for (a,b),table in restrictions.items():
                old=state[a]
                state[a]=sum(1<<k for k in bits(old) if table[k]&state[b])
                if not state[a]:return False
                if state[a]!=old:changed=True
            if not changed:break
        undecided=[a for a,b in restrictions if state[a].bit_count()>1 and state[b].bit_count()>1]
        if not undecided:return True
        i=min(undecided,key=lambda j:state[j].bit_count())
        for k in bits(state[i]):
            child=state.copy();child[i]=1<<k
            if dfs(child):return True
        return False
    return dfs([(1<<len(vals))-1 for vals in domains])
def inspect(kind):
    if kind=='single':
        missing=[covers[0]];special=[]
    else:
        v=31^cyc(0);missing=[t for t in covers if t&v==t];special=[v]
        assert len(missing)==2
    degree=[1 if t in missing else 2 for t in P]
    ok=[]
    for L in range(1,64):
        if L.bit_count()>3:continue
        if any(possible(L,c,P,degree,special) for c in range(4-L.bit_count())):ok.append(L)
    used=set(i for t in ok for i in bits(t))
    print(kind,'missing',missing,'special',special,'available outsider W intersections',ok,'possible W sites',sorted(used),flush=True)
if __name__=='__main__':
    for k in ['single','four']:inspect(k)
