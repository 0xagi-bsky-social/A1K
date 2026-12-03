"""Solver-free reconstruction and signed integer check for a seventeen-site maximum degree."""
from pathlib import Path
from collections import Counter
import json,struct,sys
P=Path(__file__).resolve().parent;S=P.parent/'stars'

def verify(m,edge):
    n,floor,nl,nr,den,num,price=json.loads((P/f'edge17/ports_{m}_{edge}_global.json').read_text());assert n is None and edge==floor
    ix=[tuple(map(int,s.split())) for s in (S/'tokens_17.txt').read_text().splitlines()]
    rs=[]
    for r in struct.iter_unpack('<4H',(S/'rows_17.bin').read_bytes()):
        d=[ix[j][0]for j in r];x=[u for t in r for u in ix[t][1:]];H=sum(z//4 for z in x);E=sum(z%4 for z in x);assert H%3==E%2==0
        h=H//3;e=E//2;mats=60+2*h+e-sum(d)
        if d.count(16)<=1 and h+e<=12 and 13<=mats<=m:rs.append((r,mats,h))
    ss=set()
    for l in (S/'stars_17.txt').read_text().splitlines():
        d,w,s,*t=map(int,l.split());key=tuple(t)
        if d==16 and s==0:continue
        if d>=15 and all(d-1-sum(z//4+z%4 for z in ix[a][1:])<8 for a in t):continue
        ss.add((d,key))
    while rs:
        rset={k for row,g,h in rs for k in row};ss={item for item in ss if rset.issuperset(item[1])}
        sset={k for d,star in ss for k in star};new=[item for item in rs if sset.issuperset(item[0])]
        if len(new)==len(rs):break
        rs=new
    assert len(ss)==nl and len(rs)==nr
    ids=sorted({j for r,g,h in rs for j in r});q=dict(zip(ids,price));pcount,rcount,negd,ht,high=price[len(ids):];assert min(negd,ht,high)>=0
    total=sum((1 if d==16 else 17)*max(0,-pcount-sum(q[j]for j in t)-high*int(d==16))for d,t in ss)
    total+=57*sum(max(0,-rcount+sum(q[j]for j in r)+negd*g+ht*h)for r,g,h in rs)
    total+=max(0,den+17*pcount+57*rcount-2*floor*negd-72*ht+high)
    assert total==num and total<den
    print('max disjoint degree',m,'min edges',floor,'star types',nl,'row types',nr,'signed bound',total,'denominator',den,flush=True)
if __name__=='__main__':verify(*map(int,sys.argv[1:]))
