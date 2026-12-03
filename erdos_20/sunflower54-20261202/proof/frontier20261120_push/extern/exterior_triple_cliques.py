"""Enumerate intersecting exterior triple supports and their board symmetries."""
from itertools import permutations
from functools import lru_cache
from hull_price import context

def clique_masks(ts):
    tri=[i for i,t in enumerate(ts) if t.bit_count()==3]
    adj=[sum(1<<j for j,b in enumerate(tri) if a!=b and ts[a]&ts[b]) for a in tri]
    def dfs(fam,P,X):
        if not(P|X):
            yield fam
            return
        p=max(bits(P|X),key=lambda j:(adj[j]&P).bit_count())
        for i in bits(P&~adj[p]):
            yield from dfs(fam|(1<<i),P&adj[i],X&adj[i])
            P^=1<<i
            X|=1<<i
    return tri,list(dfs(0,(1<<len(tri))-1,0))

def bits(m):
    while m:
        a=m&-m
        yield a.bit_length()-1
        m-=a

@lru_cache
def stabilizer(H):
    target=sorted(H);out=[]
    for perm in permutations(range(7)):
        def move(t):return sum(1<<perm[i] for i in bits(t))
        if sorted(map(move,H))==target:out.append(tuple(move(t) for t in range(128)))
    return out

def main(k,i):
    folder,H,ts,cs=context(i,7,k)
    tri,cls=clique_masks(ts)
    autos=stabilizer(tuple(H))
    index={ts[t]:j for j,t in enumerate(tri)}
    maps=[[1<<index[p[ts[t]]] for t in tri] for p in autos]
    normal={min(sum(m[j] for j in bits(Q)) for m in maps) for Q in cls}
    print(k,i,len(tri),len(cls),len(normal),flush=True)
    return tri,sorted(normal)

if __name__=='__main__':
    import sys
    for i in map(int,sys.argv[2:]):main(int(sys.argv[1]),i)
