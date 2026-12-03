"""Charge the three complete centered stars forced by two private rows with a common triple."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
import json,struct,sys
here=Path(__file__).resolve().parent
prior=here.parents[1]/'frontier20261120_push'/'next'
sys.path.insert(0,str(prior))
from catalogue import physical


def main():
    scale,prices,upper=json.loads((here/'bound_55_20_17_low7.json').read_text())
    multipliers=dict(prices);at=lambda i:multipliers.get(i,0)
    tokens=[tuple(map(int,l.split())) for l in (prior/'tokens.txt').open()]
    idx={v:i for i,v in enumerate(tokens)};ds=[v[0] for v in tokens]
    o=sorted(range(len(tokens)),key=lambda j:(ds[j]>7,j))
    coord={j:k+1 for k,j in enumerate(o)}
    pk=len(o)+1
    assert not any(at(pk+i) for i in range(6)), 'generic prices with nonzero optional constraints require recosting'
    def token_cost(j):return (1 if ds[j]<=7 else -1)*at(coord[j])
    private=idx[1,0,0,0]
    one=upper-max(0,scale-at(0)-token_cost(private))
    live={}
    for d in range(2,21):
        for i,f in enumerate(physical(d)):
            n=max(f).bit_length()
            counts=Counter(1<<j for row in f for j in range(n) if row&(1<<j))
            twins=defaultdict(list)
            for r in f:
                for v,c in counts.items():
                    if c==1 and r&v:twins[r^v].append(r)
            if not any(len(m)==2 for m in twins.values()):continue
            ts={}
            for r in f:
                freq=Counter(r&z for z in f if z!=r)
                vals=tuple(sorted(4*freq[r^v]+freq[v] for v in counts if v&r))
                ts[r]=idx[(d,*vals)]
            loss=max(0,d*at(0)+sum(token_cost(v) for v in ts.values())-scale)
            for base,mates in twins.items():
                if len(mates)!=2:continue
                s,t=mates;assert ts[s]==ts[t]
                a=base&-base;b=a^base
                for v,w in [(a,b),(b,a)]:
                    key=(counts[v],counts[w],ts[s])
                    if key not in live or loss<live[key][0]:live[key]=(loss,i)
    raw={t for t in struct.iter_unpack('<4H',(here/'low_55_7.bin').read_bytes()) if private in t}
    types=defaultdict(list)
    for (u,v,j),(loss,i) in live.items():types[u,v].append((j,loss,i))
    best=None;count=0;admissible=[]
    for ab,ac,bc in product(range(2,7),repeat=3):
        for ((x,lx,ix),(y,ly,iy),(z,lz,iz)) in product(types[ab,ac],types[ab,bc],types[ac,bc]):
            degrees=sorted(ds[t] for t in (x,y,z))
            if degrees[-1]>=17 and degrees[-2]>=16:continue
            row=tuple(sorted([private,x,y,z]))
            if row not in raw:continue
            rowloss=max(0,-sum(token_cost(t) for t in row))
            loss=lx+ly+lz+2*rowloss
            count+=1
            if upper-loss>=28*scale:
                admissible.append([x,y,z,loss,ab,ac,bc])
            if best is None or loss<best[0]:best=(loss,(ab,ac,bc),degrees,(x,y,z),(ix,iy,iz))
    print('maximum support price with at most one private point',one,'/',scale,'floor',one//scale)
    print('two private rows: marked signatures',len(live),'compatible ordered choices',count,'cheapest forced loss',best)
    if best:print('two private rows: support upper',(upper-best[0]),'/',scale,'floor',(upper-best[0])//scale)
    (here/'twin_corner_choices.json').write_text(json.dumps(admissible,separators=(',',':'))+'\n')
    print('choices affordable at 28',len(admissible),'sorted degree triples',
          dict(sorted(Counter(tuple(sorted(ds[t] for t in (x,y,z))) for x,y,z,*_ in admissible).items())))

if __name__=='__main__':main()
