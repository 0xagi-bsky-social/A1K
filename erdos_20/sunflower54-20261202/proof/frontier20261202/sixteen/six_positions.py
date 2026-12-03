from pathlib import Path
from itertools import combinations
from collections import defaultdict,Counter
import json
from coverage import here
from row19 import all_roots,trial,load_root,weight,words

def solve(i,lo):
    K=all_roots()[i];co=[sum(r>>v&1 for r in K) for v in range(17)]
    seen=Counter(); kept=[];Ts=[];rootW=sum(weight(K,r) for r in K)
    for r in K:
        vs=[v for v in range(17) if r>>v&1];tag=0
        for v in vs:
            b=1<<v;tag=8*tag+sum(((f&r)==b)+4*((f&r)==(r^b)) for f in K if f!=r)
        src=words()[tag];available=set()
        for z in src:
            ds=tuple(co[v]+sum(int(z[m]) for m in range(8) if m>>t&1) for t,v in enumerate(vs))
            available.add(ds)
        Ts.append((vs,available))
    sites,rows,edges=trial(i,15,True,force_high=4)
    for seven in combinations(set(range(17))-set(lo),4):
        for a in set(range(17))-set(lo)-set(seven):
            deg=[6 if v in lo else 7 if v in seven else 14 if v==a else 15 for v in range(17)]
            seen['all']+=1
            if not all(tuple(deg[x] for x in vs) in avail for vs,avail in Ts):continue
            seen['row-possible']+=1
            upper=rootW;good=True
            for v,d in enumerate(deg):
                selected=sites[v][sites[v][:,0]==d]
                if not len(selected):good=False;break
                upper+=int(selected[:,1].max())
            if not good or upper<12216:continue
            seen['site-possible']+=1
            res=trial(i,15,True,force_high=4,profiles=[g[:,0]==d for g,d in zip(load_root(i)[0],deg)])
            if len(res)!=3:continue
            seen['projection-possible']+=1;kept.append(deg)
    print('minimum six',i,dict(seen),'remaining',len(kept),flush=True)
    (here/f'six_placements_{i}.json').write_text(json.dumps(kept)+'\n');load_root.cache_clear()
if __name__=='__main__':
    solve(31,[0,2]);solve(32,[0,1])
