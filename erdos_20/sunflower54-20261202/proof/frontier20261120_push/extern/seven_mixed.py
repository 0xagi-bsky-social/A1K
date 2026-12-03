"""Use all 32 exterior projections while allowing every possible red outsider."""
from itertools import combinations
import sys,json,io
from narrow_price import P,sf,replay
from clp_price import find
from pair_counts import search

def system(v,H,force_single_red=True,shore=18):
    t=len(H);full=(1<<t)-1
    def hits(u):return sum(1<<i for i,h in enumerate(H) if u&h)
    def eligible(u):
        k=u.bit_count();h=hits(u)
        if k not in (1,2,3) or any(sf(u,a,b) for a,b in combinations(H,2)):return False
        if h!=full and (k==3 or h.bit_count()<(t-5 if shore==18 else 0)):return False
        return True
    ts=[u for u in range(1,1<<v) if eligible(u)]
    z=len(ts);hs=list(map(hits,ts));red={i for i,u in enumerate(ts) if (force_single_red and u.bit_count()==1) or hs[i]!=full};cuts={}
    def add(J,b):
        J=tuple(sorted(J))
        if J:cuts[J]=min(cuts.get(J,999),b)
    add(red,5 if shore==18 else 2)
    for u in range(1,1<<v):
        k=u.bit_count()
        if k<=3:add([i for i,s in enumerate(ts) if s&u==u],[0,16,6,2][k]-sum(h&u==u for h in H))
    for h in H:
        for u in {s&h for s in ts}:
            add([i for i,s in enumerate(ts) if s&h==u],[20-shore,8,3,1][u.bit_count()]-sum(g!=h and g&h==u for g in H))
    for i,u in enumerate(ts):
        if any(u&h==u for h in H):add([i],[0,8,3,1][u.bit_count()])
    n=z+t;adj=[0]*n
    for i,j in combinations(range(n),2):
        if i>=z:meet=True
        elif j>=z:meet=bool(hs[i]>>(j-z)&1)
        else:meet=bool(ts[i]&ts[j] or (full^(hs[i]|hs[j])))
        if meet:adj[i]|=1<<j;adj[j]|=1<<i
    def labels(x):
        while x:
            b=x&-x;yield b.bit_length()-1;x^=b
    def bk(R,A,B):
        if not(A|B):
            J=list(labels(R&((1<<z)-1)));add(J,20-(R>>z).bit_count());add(red.intersection(J),20-shore);return
        q=max(labels(A|B),key=lambda i:(A&adj[i]).bit_count());pos=A&~adj[q]
        while pos:
            b=pos&-pos;i=b.bit_length()-1;bk(R|b,adj[i]&A,adj[i]&B);A^=b;B|=b;pos^=b
    bk(0,(1<<n)-1,0)
    return ts,sorted((list(J),b) for J,b in cuts.items())
def go():
    mode=sys.argv[1];folder=P/'cps_seven_mixed';folder.mkdir(exist_ok=True);cases=json.loads((P/'cps_18_7_7/cases.json').read_text())
    elig=[int(row[0].split('/')[1].split('.')[0]) for l in (P/'cps_18_7_7/out.txt').read_text().splitlines() if (row:=l.split())[2]=='1']
    out=[]
    for i in elig:
        ts,cs=system(7,cases[i]);d,w=find(len(ts),cs);b=replay(len(ts),cs,d,w)
        out.append([i,d,w,b]);print(i,len(ts),b/d,flush=True)
        if b>=32*d and mode=='gen':
            o=io.StringIO();res=search(7,cases[i],ts,cs,32,with_fibers=True,export=o)
            if res is not None:o.write('0 1 0 0\n')
            (folder/f'{i}.in').write_text(o.getvalue())
    (folder/'prices.json').write_text(json.dumps(out)+'\n')
if __name__=='__main__':go()
