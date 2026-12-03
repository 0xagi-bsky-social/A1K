"""An induced pair of unrelated edges has no common nonneighbor in the cyclic bases used here."""
from itertools import combinations
def verify(k):
    n=3*k-1
    adj=[{(x+i)%n for i in range(k,2*k)} for x in range(n)]
    edges=[(x,y) for x,y in combinations(range(n),2) if y in adj[x]]
    count=0
    for (u,v),(x,y) in combinations(edges,2):
        if len({u,v,x,y})!=4 or {x,y}&(adj[u]|adj[v]):continue
        assert len(adj[u]|adj[v]|adj[x]|adj[y])==n
        count+=1
    print(k,n,count)
if __name__=='__main__':
    for k in range(1,10):verify(k)
