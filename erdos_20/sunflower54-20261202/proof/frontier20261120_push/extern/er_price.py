"""Integer verified clique and fibre prices for eighteen actual rows on ten sites."""
from itertools import combinations
from pathlib import Path
import sys,json
from narrow_price import sf,replay,canonical,P
from clp_price import find

def system(H,reserve=8):
    full=(1<<18)-1
    def hits(a):
        return sum(1<<i for i,h in enumerate(H) if a&h)
    ts=[0]+[u for u in range(1,1024) if u.bit_count()<=3 and
        (u.bit_count()<=2 or hits(u)==full) and not any(sf(u,h,j) for h,j in combinations(H,2))]
    z=len(ts);hit=[hits(u) for u in ts];cuts={}
    def add(ix,c):
        ix=tuple(sorted(ix))
        if ix:cuts[ix]=min(c,cuts.get(ix,999))
    for u in range(1,1024):
        k=u.bit_count()
        if k<=3:add([i for i,a in enumerate(ts) if a&u==u],[0,16,6,2][k]-sum(h&u==u for h in H))
    for j,h in enumerate(H):
        for u in {a&h for a in ts}:
            add([i for i,a in enumerate(ts) if a&h==u],[20,8,3,1][u.bit_count()]-sum(g!=h and g&h==u for g in H))
    for i,u in enumerate(ts):
        if u and any(h&u==u for h in H):add([i],[0,8,3,1][u.bit_count()])
    red=[i for i in range(1,z) if hit[i]==full];add(red,5)
    add([0],13 if red else 9)
    # The weighted clique of type vertices (0 = empty), plus genuine H rows.
    # Positive members all meet, within each type. Distinct nonred types
    # avoiding any same h must meet each other by the empty-core exclusion.
    n=z+len(H);adj=[0]*n
    for i,j in combinations(range(n),2):
        if i>=z: meets=True
        elif j>=z: meets=bool(hit[i]>>(j-z)&1)
        else: meets=bool(ts[i]&ts[j] or (full^(hit[i]|hit[j])))
        if meets:adj[i]|=1<<j;adj[j]|=1<<i
    def labels(x):
        while x:
            b=x&-x;yield b.bit_length()-1;x-=b
    def visit(r,a,b):
        if not(a|b):
            add(list(labels(r&((1<<z)-1))),20-(r>>z).bit_count());return
        pivot=max(labels(a|b),key=lambda i:(a&adj[i]).bit_count())
        p=a&~adj[pivot]
        while p:
            bit=p&-p;i=bit.bit_length()-1
            visit(r|bit,a&adj[i],b&adj[i]);a^=bit;b|=bit;p^=bit
    visit(0,(1<<n)-1,0)
    return ts,sorted((list(J),c-reserve*(0 in J)) for J,c in cuts.items())

def run():
    mode=sys.argv[1];out=P/'er_prices.jsonl';sources=sys.argv[2:]
    prev={tuple(a):r for a,r in map(json.loads,out.read_text().splitlines())} if out.exists() else {}
    Hs=sorted({tuple(map(int,l.split()[1:])) for n in sources for l in (P/n).read_text().splitlines() if l.startswith('ten ')})
    print('orbits',len(Hs),flush=True)
    for H in Hs:
        if mode=='gen' and H in prev:continue
        ts,cs=system(H)
        if mode=='gen':
            d,w=find(len(ts),cs);b=replay(len(ts),cs,d,w)
            prev[H]=[d,w,b]
            with out.open('a') as f:f.write(json.dumps([H,[d,w,b]],separators=(',',':'))+'\n')
        else:d,w,b=prev[H];assert b==replay(len(ts),cs,d,w)
    vals=[prev[h][2]/prev[h][0] for h in Hs]
    print('excluded',sum(v<31 for v in vals),'open',sum(v>=31 for v in vals),'peak',max(vals,default=0),flush=True)
if __name__=='__main__':run()
