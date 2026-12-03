"""Match low eight-point links simultaneously inside the unique sixteen-point's link."""
import ast,json,sys
from collections import Counter
from functools import reduce,cache
from itertools import combinations_with_replacement
from operator import or_
from pathlib import Path
here=Path(__file__).resolve().parent;low=here.parent/'low4';old=here.parents[1]/'frontier20261120_push/next'
K8=[];K16=[]
for line in (old/'all_links.txt').open():
    s=line.split()
    if s[0] in ('8','16'):(K8 if s[0]=='8' else K16).append(tuple(map(int,s[1:])))
deck=[list(map(int,s.split()))[1:] for s in (low/'eight_cards.txt').open()]
valid7={}
for m in (15,16):
    text=(low/f'h60_order55_max{m}_seven.log').read_text()
    valid7[m]=set(ast.literal_eval(text.split('projected survivors ')[-1]))
def common(K,p):
    if p<0:return ()
    E=[r^(1<<p) for r in K if r>>p&1];blocks=[]
    while E:
        a=E.pop();size=1
        while True:
            touched=[t for t in E if t&a]
            if not touched:break
            for t in touched:a|=t;E.remove(t)
            size+=len(touched)
        blocks.append((size,a.bit_count()))
    return tuple(sorted(blocks))
cards={}
for i,K in enumerate(K8):
    if not set(deck[i])<=valid7[15]|valid7[16]:continue
    sites=reduce(or_,K).bit_length()
    for p in range(-1,sites):
        if all(t in valid7[15 if p>=0 and e>>p&1 else 16] for e,t in zip(K,deck[i])):cards[i,p]=common(K,p)
cross={j:[(sum(1<<i for i,r in enumerate(K) if r>>x&1),common(K,x)) for x in range(17)] for j,K in enumerate(K16)}
@cache
def disjoint_marks(j,kinds):
    masks=[v for v,g in cross[j] if g in kinds];zero=masks.count(0)
    masks=list(v for v in masks if v)
    def count(i,occupied):
        if i==len(masks):return 0
        z=count(i+1,occupied)
        return z if occupied&masks[i] else max(z,1+count(i+1,occupied|masks[i]))
    return zero+count(0,0)
def inventory(h):
    for small in combinations_with_replacement(range(8,15),17-h):
        if sum(small)+h*15!=208:continue
        if sum(k for k in small if k<=9)>53:continue
        yield (*small,*([15]*h),16)
def run(h,colored=False):
    hyper={}
    if colored:
        raw=json.loads((low/'hereditary56_16_histograms.json').read_text())
        assert len(raw)==20
        for i,options in raw.items():
            for peak,counts,n in options:
                p=peak.bit_length()-1
                assert n>0 and (int(i),p) in cards
                hyper.setdefault((int(i),p),set()).add(tuple(counts))
    counts=Counter()
    for H in inventory(h):
        count8=H.count(8);hi=sum(v>=11 for v in H)
        types=set();candidates={};hist=[H.count(v)-(v==8) for v in range(8,17)]
        for (i,p),g in cards.items():
            sz=reduce(or_,K8[i]).bit_count()
            if sz+(p==-1)>hi:continue
            if colored and not any(all(x<=y for x,y in zip(a,hist)) for a in hyper.get((i,p),())):continue
            candidates[i,p]=g;types.add(g)
        passed=[j for j in cross if not count8 or disjoint_marks(j,tuple(sorted(types)))>=count8]
        counts['hist']+=1;counts['histopen']+=bool(passed);counts['rootpairs']+=len(passed)
        print('hist',*H,'eight types',len(candidates),'sixteen roots',len(passed),*passed)
        if h==10:print('required low types',candidates,'maximum marked eight positions in each sixteen-link',
                        sorted(Counter(disjoint_marks(j,tuple(sorted(types))) for j in cross).items()))
    print('total',h,dict(counts))
if __name__=='__main__':run(int(sys.argv[1]),'--colored' in sys.argv)
