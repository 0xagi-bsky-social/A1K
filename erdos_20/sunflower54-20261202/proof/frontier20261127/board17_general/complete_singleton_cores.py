"""Exhaust the residual disjoint neighborhoods, extending each to 56 when necessary."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import json,sys
P=Path(__file__).resolve().parent
def sf(a,b,c):return ((a&b)|(b&c)|(a&c))&~(a&b&c)==0
def items(m):
    while m:
        k=m&-m;yield k.bit_length()-1;m-=k
def cover(vertices,adj):
    groups=[];S=vertices
    while S:
        a=0;left=S
        while left:
            i=(left&-left).bit_length()-1;a|=1<<i
            S&=~(1<<i);left&=~((1<<i)|adj[i])
        groups.append(a)
    return groups

def run_case(A,B,C,pool,H,board=14,d=4):
    R=15<<board;p=board+3
    fixed=[R]+[t|(1<<(board+j)) for j,rows in enumerate((A,B,C)) for t in rows]
    degrees=lambda fam:[sum(t>>j&1 for t in fam) for j in range(board+4)]
    masks=[sum(1<<i for i,t in enumerate(pool) if t>>j&1) for j in range(board)]
    def compat(z,X):
        return all(not sf(z,a,b) for a,b in combinations(X,2))
    def graph(vs,F):
        return [sum(1<<j for j,v in enumerate(vs) if j!=i and all(not sf(x,v,t) for t in F)) for i,x in enumerate(vs)]
    stats=Counter();picked=[]
    full=[sum(1<<j for j in xx) for xx in combinations(range(board+4),4)]
    def actual(G):
        assert len(G)==len(set(G)) and all(r.bit_count()==4 for r in G)
        assert not any(sf(*t) for t in combinations(G,3))
        return all(sum(not(t&v) for t in G)<=20 for v in G) and all(x<=(d if j==p else 14) for j,x in enumerate(degrees(G)))
    def finish(tail):
        F=fixed+tail;assert actual(F);N=56-len(F);occ=degrees(F);miss=[sum(not(a&b) for b in F) for a in F]
        pot=[a for a in full if a&R and a not in F and sum(not(a&b) for b in F)<=20 and
             all((a&b) or x<20 for b,x in zip(F,miss)) and all(occ[j]<(d if j==p else 14) for j in items(a)) and compat(a,F)]
        if len(pot)<N:stats['size capacity']+=1;return False
        adj=graph(pot,F);chosen=[]
        def walk(bits,k):
            stats['extension nodes']+=1
            if not k:
                G=F+chosen
                if actual(G) and degrees(G)[p]==d:
                    raise RuntimeError(('actual witness of size 56',G))
                return False
            if bits.bit_count()<k:return False
            cl=cover(bits,adj)
            if len(cl)<k:return False
            for idx in reversed(range(k-1,len(cl))):
                for i in items(cl[idx]):
                    if not (bits>>i&1):continue
                    bits^=1<<i;a=pot[i]
                    if any(sf(a,b,c) for b,c in combinations(chosen,2)):continue
                    chosen.append(a);walk(bits&adj[i],k-1);chosen.pop()
        walk((1<<len(pot))-1,N);return False
    limits=[min(11 if H>=19 else 14,14-x) for x in degrees(fixed)[:board]]
    adj=graph(pool,fixed);fneed=[H+sum(not(t&v) for v in fixed)-20 for t in fixed]
    hits=[sum(1<<i for i,v in enumerate(pool) if v&t) for t in fixed]
    def search(bits,k,caps,filled):
        stats['neighborhood nodes']+=1
        if any(m+min(k,(s&bits).bit_count())<n for m,s,n in zip(filled,hits,fneed)):return
        if not k:
            stats['neighborhoods']+=1;finish([pool[i] for i in picked]);return
        if bits.bit_count()<k:return
        cl=cover(bits,adj)
        if len(cl)<k:return
        for j in reversed(range(k-1,len(cl))):
            for i in list(items(cl[j])):
                if not(bits>>i&1):continue
                bits^=1<<i;a=pool[i];nxt=bits&adj[i]
                if any(sf(a,pool[u],pool[v]) for u,v in combinations(picked,2)):continue
                new=caps.copy()
                for t in items(a):
                    new[t]-=1
                    if new[t]==0:nxt&=~masks[t]
                if min(new)<0:continue
                picked.append(i);search(nxt,k-1,new,[v+int(bool(a&r)) for v,r in zip(filled,fixed)]);picked.pop()
    search((1<<len(pool))-1,H,limits,[0]*len(fixed))
    return dict(stats)

def main():
    p=Path(sys.argv[1]);H=int(sys.argv[2]);d=int(sys.argv[3]) if len(sys.argv)>3 else 4
    counts=Counter();cases=0
    for row in p.open():
        cells=[list(map(int,p.strip(',').split(','))) for p in row.split()];assert len(cells)==4
        s=run_case(*cells,H,d=d);counts.update(s);cases+=1
    print('opened',p.name,'systems',cases,'terminal counts',dict(counts),flush=True)
if __name__=='__main__':main()
