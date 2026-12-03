"""A near-tight verified root-price removes every individual role or joined row losing too much."""
import json
from center_price import parse
from price import here

def cuts(cid,d,i,ns):
 f=here/f'anchor{cid}_{d}';price=json.loads((f/f'root{i}.json').read_text())
 assert price.get('open') and price['scale']>0
 dg={int(j):v for j,v in price['degree_prices'].items()}
 pi={tuple(t):v for t,v in price['token_prices']};sc=price['scale']
 _,_,W,F,D=parse(f/f'ports{i}.txt',ns)
 def point(p):
  g,w,t=p[:3];return w*sc-dg[g]-sum(pi.get(z,0) for z in t)
 def row(r):return sum(pi.get(z,0) for z in r)
 bestD=[max(map(point,b)) for b in D]; bestF=[max(map(row,r)) for r in F]
 U=W*sc+sum((ns[g]-(g==d))*v for g,v in dg.items())+sum(bestD)+sum(bestF)
 assert U==price['upper']
 gap=U-11940*sc
 return (lambda q,p:bestD[q]-point(p)<=gap),(lambda j,r:bestF[j]-row(r)<=gap)
