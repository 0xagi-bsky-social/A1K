"""The residual cases meet all eight marked q-faces. Bound their traces on these six/seven sites."""
from itertools import combinations
from collections import Counter
from functools import cache
from missing19 import solve,sf
from fullstars56 import F,H,bit
import json,sys
Q=tuple(bit((a,b,c)) for a in (0,1) for b,c in combinations((2,3,4),2))+(bit((0,1,5)),bit((0,1,6)))
D=[tuple(x for x in F if x not in (F[0],other)) for other in (next(r for r in F[1:] if (r&F[0]).bit_count()==1),next(r for r in F[1:] if (r&F[0]).bit_count()==2))]+[Q]
def cliques(graph):
    def rec(done,candidates,seen):
        if not(candidates|seen):yield done;return
        all0=candidates|seen;u=max((j for j in range(len(graph)) if (all0>>j)&1),key=lambda i:(graph[i]&candidates).bit_count());rest=candidates&~graph[u]
        while rest:
            z=rest&-rest;j=z.bit_length()-1;yield from rec(done|z,candidates&graph[j],seen&graph[j]);rest^=z;candidates^=z;seen|=z
    yield from rec(0,(1<<len(graph))-1,0)
def model(k):
    q=D[k];n=max(q).bit_length();T=[x for x in range(1<<n) if x.bit_count()<=4 and all(x&r for r in q)];cap=[(0,16,6,2,1)[s.bit_count()]-sum((r&s)==s for r in q) for s in T];A={}
    def cut(co,b):
        row=tuple(sorted(co.items()))
        if row:A[row]=min(A.get(row,b),b)
    for t in range(1,1<<n):
        h=t.bit_count()
        if h>3:continue
        cut({i:1 for i,x in enumerate(T) if (x&t)==t},(0,16,6,2)[h]-sum((r&t)==t for r in q))
    graph=[sum(1<<j for j,y in enumerate(T) if x&y and i!=j) for i,x in enumerate(T)]
    for C in cliques(graph):cut({i:1 for i in range(len(T)) if C>>i&1},12)
    for i,x in enumerate(T):
        for j,y in enumerate(T[:i]):
            if max(x.bit_count(),y.bit_count())==4 and any(sf(x,y,r) for r in q):
                cut({i:cap[j],j:cap[i]},cap[i]*cap[j])
    return (len(T),sorted(A.items()),cap,Counter(range(len(T))),len(T))
def main():
    fn=H/'external8-transversal.json';check=sys.argv[1]=='check';old=json.loads(fn.read_text()) if check else None;res=[]
    for j in range(3):
        m=model(j);cert,upper=solve(m,old[j]['cert'] if check else None);doc=dict(j=j,fixed=list(D[j]),traces=m[0],rows=len(m[1]),cert=cert,upper=upper);print('eight transversal',j,m[0],len(m[1]),upper);res.append(doc)
    if check:assert old==res
    else:fn.write_text(json.dumps(res,separators=(',',':'))+'\n')
if __name__=='__main__':main()
