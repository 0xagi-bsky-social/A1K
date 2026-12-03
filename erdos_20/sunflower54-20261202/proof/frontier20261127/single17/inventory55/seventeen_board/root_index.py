"""Identify the rooted physical catalogue by an explicit point permutation."""
from pathlib import Path
here=Path(__file__).resolve().parent;front=here.parents[2]
def isomap(A,B):
    n=max(A).bit_length()
    if n!=max(B).bit_length():return
    V=range(n);a=[[sum((t&(1<<i|1<<j))==1<<i|1<<j for t in A) for j in V] for i in V];b=[[sum((t&(1<<i|1<<j))==1<<i|1<<j for t in B) for j in V] for i in V]
    def dfs(m):
        if len(m)==n:return m
        opts={}
        for i in V:
            if i in m:continue
            candidates=[j for j in V if j not in m.values() and a[i][i]==b[j][j] and sorted(a[i])==sorted(b[j]) and all(a[i][v]==b[j][w] for v,w in m.items())]
            opts[i]=[j for j in candidates if all(((1<<i|1<<v|1<<x) in A)==((1<<j|1<<w|1<<y) in B) for v,w in m.items() for x,y in m.items() if v<x)]
        i=min(opts,key=lambda i:len(opts[i]))
        for j in opts[i]:
            out=dfs({**m,i:j})
            if out is not None:return out
    ans=dfs({})
    if ans is not None:assert {sum(1<<ans[j] for j in V if t>>j&1) for t in A}==B
    return ans
if __name__=='__main__':
    B=[set(map(int,(front/f'single17/first_{i}.txt').read_text().split())) for i in range(11)]
    A=[set(map(int,l.split()[1:])) for l in (front/'board17_general/pairwide_links.txt').open() if l.startswith('17 ')]
    for i,x in enumerate(A):
        yes=[(j,p) for j,y in enumerate(B) if (p:=isomap(x,y)) is not None];assert len(yes)==1
        j,p=yes[0];print(i,j,*[p[k] for k in range(len(p))],flush=True)
