"""Select a least-cost donor and retain only physically compatible p-free counts on its shared rows."""
from collections import defaultdict
from pathlib import Path
import sys
from row_consistency import here,load_root,trial,all_roots
from local_donors import table


def swap_middle(z):
    a=z//32768;b=z//1024%32;c=z//32%32;d=z%32
    return 32768*a+1024*c+32*b+d


def build(i,blocks=12,kind=""):
    prefix=kind+"_" if kind else ""
    orbit,costs,_=table(i);cover=[tuple(map(int,l.split())) for l in (here/f'{prefix}donors_{i}.txt').open()]
    cover.sort(key=lambda t:(costs[t],t))
    used=defaultdict(list);n=len(cover);squared=0
    with (here/f'{prefix}frames_{i}.tmp').open('w') as out:
        for k in range(blocks):
            candidates=cover[n*k//blocks:n*(k+1)//blocks]
            ban=[used[orbit[j]] if j<len(orbit) else [] for j in range(17)]
            data=trial(i,15,True,ban=ban)
            if len(data)==3:
                sites,rows,edgecols=data;link=all_roots()[i];slots=defaultdict(list)
                for e,angles in enumerate(edgecols):
                    for v,x,y,col in angles:slots[v].append((link[e],col,x>y))
                for v,d,w in candidates:
                    seq=sites[v]
                    seq=seq[(seq[:,0]==d)&(seq[:,1]==w)]
                    if len(seq)==0:continue
                    pos=sorted(slots[v]);assert 1<=len(pos)<=6
                    counts=set()
                    for observable in seq.tolist():
                        counts.add(tuple(swap_middle(observable[col]) if swapped else observable[col]
                                         for _,col,swapped in pos))
                    for r in sorted(counts):print(v,d,w,len(r),*r,file=out)
                    squared+=len(counts)
            for v,d,w in candidates:used[v].append(2048*d+w)
    (here/f'{prefix}frames_{i}.tmp').replace(here/f'{prefix}frames_{i}.txt')
    print(i,n,'groups',squared,'feasible frame signatures',flush=True)
    load_root.cache_clear()


if __name__=='__main__':
    for x in sys.argv[1:]:build(int(x))
