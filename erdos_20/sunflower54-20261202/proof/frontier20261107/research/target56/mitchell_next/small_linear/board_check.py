"""Independent maximum-degree-root graph generation for all remaining cores."""
from itertools import combinations,product
from reduction import HERE,inds
import json

def mapping(g,h):
    n=len(g)
    def dfs(i,mp,free):
        if i==n:return True
        for a in free:
            if g[i].bit_count()==h[a].bit_count() and all((g[i]>>j&1)==(h[a]>>b&1) for j,b in enumerate(mp)):
                if dfs(i+1,mp+(a,),free-{a}):return True
        return False
    return dfs(0,(),set(range(n)))

def generate(k):
    out=[];t=0
    minimum=k-5;edge_cap=19-4*k+k*(k-1)//2
    for d in range(minimum,k):
        A=tuple(range(1,1+d));B=tuple(range(1+d,k));pairs=list(combinations(B,2))
        for nb in range(1<<len(pairs)):
            E=[0]*k
            for a in A:E[a]|=1;E[0]|=1<<a
            for j,(a,b) in enumerate(pairs):
                if nb>>j&1:E[a]|=1<<b;E[b]|=1<<a
            if max(x.bit_count() for x in E)>d or any(E[a]&E[b] for a,b in pairs if E[a]>>b&1):continue
            opts=[sum(1<<j for j in s) for m in range(max(0,minimum-1),min(len(B),d-1)+1)
                  for s in combinations(B,m) if all(not E[a]>>b&1 for a,b in combinations(s,2))]
            for ls in product(opts,repeat=d):
                F=E[:]
                for a,ns in zip(A,ls):
                    F[a]|=ns
                    for b in inds(ns):F[b]|=1<<a
                deg=[x.bit_count() for x in F]
                if min(deg)<minimum or max(deg)>d or sum(deg)>2*edge_cap:continue
                t+=1
                if not any(mapping(F,g) for g in out):out.append(F)
    return t,out

def main():
    data=json.loads((HERE/'boards.json').read_text())
    for k in (5,6,7):
        labelled,g=generate(k);expect=data[str(k)]
        assert len(g)==len(expect) and all(sum(mapping(r['graph'],h) for h in g)==1 for r in expect)
        for r in expect:
            core=r['core'];n=max(core).bit_length()
            assert all(x.bit_count()==4 for x in core) and n<=19
            # Independent labelled column count with explicit intersections.
            candidates=0
            for idx in combinations(range(19),4):
                x=sum(1<<j for j in idx)
                if x in core:continue
                hits=[x&h for h in core]
                if max(z.bit_count() for z in hits)<2:continue
                if any(hits[a]==hits[b]==core[a]&core[b] for a,b in combinations(range(k),2)):continue
                candidates+=1
            assert candidates==r['columns']
        print(k,'pointed labelled',labelled,'shapes',len(g),'all column counts match',flush=True)
if __name__=='__main__':main()
