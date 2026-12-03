"""Account for how an actual common disjoint row hits each complete frame-site star."""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import sys
P=Path(__file__).resolve().parent
def run(ov):
    R=15;S=113 if ov==1 else 51;pts=[p for p in range((R|S).bit_length()) if p and (R|S)>>p&1]
    options=defaultdict(lambda:defaultdict(list))
    for l in (P/f'lowtwo_anchor{ov}.txt').open():
        s,*rr=map(int,l.split());options[s][tuple(x>>3 for x in rr)].append(tuple(rr))
    assert all(options[s] for s in pts)
    totals=Counter();survivors=[]
    for i,l in enumerate((P/f'lowtwo_pair_surviving_frames{ov}.txt').open()):
        v=iter(map(int,l.split()));f=dict(zip(v,v));k=f[0]
        # With empty intersection of petals the low site can be split if no
        # third row is disjoint from both. If there is one empty row, deleting
        # it and attaching one private twin to each unsaturated triple gains one row.
        if ov==1 and not k:totals['split']+=1;continue
        mates=tuple(sum(z for a,z in f.items() if a!=t and a&(t^1)==t^1) for t in (R,S))
        if ov==1 and k==1 and mates==(0,0):totals['grow']+=1;continue
        dom={s:options[s].get(tuple(x for x,n in sorted(f.items()) for _ in range(n) if x>>s&1),[]) for s in pts}
        order=sorted(pts,key=lambda s:len(dom[s]));at=Counter();sel={};distinct=set()
        def join(j):
            at['node']+=1
            if j<len(order):
                s=order[j]
                for rr in dom[s]:
                    if any(tuple(x for x in rr if (x>>3)>>t&1)!=tuple(x for x in other if (x>>3)>>s&1) for t,other in sel.items()):continue
                    sel[s]=rr;join(j+1);del sel[s]
                return
            t={R<<3:1,S<<3:1}
            for rr in sel.values():
                for code,n in Counter(rr).items():
                    if code in t:assert t[code]==n
                    else:t[code]=n
            assert sum(t.values())==56-k
            m=sum(n for x,n in t.items() if not (x&7))
            if m>20:return
            if m>=19 and any(sum(n for x,n in t.items() if not (x&7) and (x>>3)>>p&1)>11 for p in pts):return
            if any(sum(n for x,n in t.items() if (x&7)==a)>b for a,b in [(1,40),(2,18),(3,4)]):return
            lower=4+(k-1)+sum((x&7)*n for x,n in t.items())
            if lower>56:return
            if any(4+(k-1)+sum((x&7)*n for x,n in t.items() if not((x>>3)&h))>44 for h in (R,S)):return
            at['success']+=1;distinct.add(tuple(sorted(t.items())))
        join(0);totals.update(at);totals['distinct']+=len(distinct)
        if distinct:survivors.append(i)
        print('frame',i,'options',[len(dom[s]) for s in order],'joined',at['node'],'admissible',len(distinct),flush=True)
    print('overlap',ov,dict(totals),'surviving frame indices',survivors,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
