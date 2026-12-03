"""A unique colored point can be replayed using only the sizes of the paths and cycles."""
from collections import Counter
from pathlib import Path
from itertools import combinations
import json,sys
here=Path(__file__).resolve().parent
raw=here.parents[1]/'frontier20261120_push/next'
def graph_key(k,bit):
    edges=[e^bit for e in k if e&bit]
    parts=[]
    while edges:
        union=edges.pop();size=1
        while True:
            hit=next((j for j,x in enumerate(edges) if x&union),None)
            if hit is None:break
            union|=edges.pop(hit);size+=1
        points=union.bit_count()
        assert size==points or size==points-1
        parts.append((1<<(points+1))+(size==points))
    parts.sort();assert len(parts)<=2
    return (256*parts[0]+(parts[1] if len(parts)>1 else 0)+1) if parts else 0
def main(path,domain):
    c=json.loads(path.read_text());scale,eta=c['scale'],c['eta'];p=c['spectrum'];b=c['black'];assert p[b-9]==1 and eta<=scale
    price={(kind,int(key)):v for kind,key,v in c['prices']};V=c['sites']
    def get(t,mode='t'):return price.get((mode,t),0)
    sig={tuple(sorted(map(int,s.split()))) for s in Path(str(domain)+'.stars').open()}
    rows={tuple(sorted(map(int,s.split()))) for s in Path(str(domain)+'.rows').open()}
    tok=[tuple(map(int,s.split())) for s in (raw/'tokens.txt').open()]
    ids={t:i for i,t in enumerate(tok)}
    sc=[3*(2*d-1-sum(x//4+x%4 for x in t))-sum(x//4 for x in t) for d,*t in tok]
    supported=set();rowmax=-10**25;phys=choices=0
    for r in rows:
        h=sum(tok[t][0]==b for t in r);assert h<2
        keys=[5*t+h+1 for t in r];supported.update(keys)
        div,rem=divmod(sum(sc[t] for t in r),6);assert rem==0
        delta=div-36;rowmax=max(rowmax,sum(get(key) for key in keys)-6*eta*delta)
    best={}
    for line in (raw/'all_links.txt').open():
        d,*k=map(int,line.split());n=max(k).bit_length()
        if not 9<=d<=14 or not p[d-9] or n>=V:continue
        tt=[]
        for e in k:
            tag=[]
            for j in range(n):
                bit=1<<j
                if e&bit:tag.append(sum((f&e==bit)+4*(f&e==e^bit) for f in k if f!=e))
            tt.append(ids[(d,*sorted(tag))])
        if tuple(sorted(tt)) not in sig:continue
        phys+=1
        w=3*d*d+sum(6 if not a&f else -2 if (a&f).bit_count()==2 else 0 for a,f in combinations(k,2))
        if b==d:
            options=[([5*t+2 for t in tt],sum(get(graph_key(k,1<<j),'g') for j in range(n) if graph_key(k,1<<j)))]
        else:
            options=[]
            for j in range(min(n+1,V-1)):
                key=graph_key(k,1<<j)
                options.append(([5*t+1+int(bool(e&(1<<j))) for t,e in zip(tt,k)],-get(key,'g') if key else 0))
        for ts,gain in options:
            if not all(t in supported for t in ts):continue
            choices+=1
            reward=w*scale-sum(get(t) for t in ts)-gain
            best[d]=max(best.get(d,-10**25),reward)
    total=72*eta+55*rowmax+sum(h*best[g+9] for g,h in enumerate(p) if h)
    print('stars',len(sig),'rows',len(rows),'physical',phys,'placements',choices,'grade maxima',best,'row maximum',rowmax,'integer upper',total,'threshold',11952*scale,'margin',total-11952*scale)
    assert total<11952*scale
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]))
