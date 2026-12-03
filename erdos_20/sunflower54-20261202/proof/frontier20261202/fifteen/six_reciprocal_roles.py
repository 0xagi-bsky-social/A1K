"""Price fully reciprocal six-link port words against both point-charge budgets."""
import ast
import inspect
import json
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
lo=here.parents[1]/'frontier20261127'/'low4'
sys.path.insert(0,str(lo))
import reciprocal_small as rs

shapes=defaultdict(list)
for line in (rs.old/'all_links.txt').open():
    d,*rows=map(int,line.split())
    if 6<=d<=15:shapes[d].append(tuple(rows))

def port_states():
    src=inspect.getsource(rs.run)
    insert='''            for state in sorted(states): collect(idx,state)
'''
    src=src.replace('            live.append(idx)',insert+'            live.append(idx)')
    vals=[]
    def collect(i,z):
        assert i==231
        vals.append(z)
    space=dict(rs.__dict__,collect=collect)
    exec(src,space)
    space['run'](55,15,6,59,1)
    assert len(vals)==625
    return vals

def weight(K):
    d=len(K)
    return sum(3*d+3*sum(not (r&e) for e in K)-sum((r&e).bit_count()==2 for e in K) for r in K)

def graph(K,v):
    edges=[r^v for r in K if r&v]
    if not edges:return 0
    if len(edges)==1:return 1
    if len(edges)==2 and not(edges[0]&edges[1]):return 2
    return -1

def evaluate():
    states=port_states()
    root=shapes[6][231];W=weight(root)
    results={}
    for board in (17,18):
        cats=defaultdict(list);none=defaultdict(int)
        for d in range(6,16):
            for i,K in enumerate(shapes[d]):
                if max(K).bit_length()>=board:continue
                w=weight(K);none[d]=max(none[d],w)
                if d<14:continue
                raw=list(rs.marked(K))
                for j in range(max(K).bit_length()):
                    v=1<<j;g=graph(K,v)
                    if g<=0:continue
                    tags=tuple(sorted((t,m[v])for t,m in raw if v in m))
                    b=sum(rs.W[t] for t,_ in tags)
                    cats[d,g,tags].append((w,b,i,j))
        full=Counter();survivors=[];bounds=defaultdict(dict)
        for ix,z in enumerate(states):
            # The complete tagged role includes the charge, which is fixed by its tokens.
            opts=[cats[d,graph(root,v),ports] for v,d,ports in z]
            if not all(opts):continue
            totalB=sum(o[0][1] for o in opts)
            if totalB+W<6*(56-20)*6:continue
            topW=sum(max(t[0] for t in o) for o in opts)+W
            base=[6,*[d for v,d,ports in z]]
            need=220-sum(base)
            for rem in combinations_with_replacement(range(6,16),board-len(base)):
                if sum(rem)!=need:continue
                H=tuple(sorted((*base,*rem)));ub=topW+sum(none[d] for d in rem)
                best=bounds[H].get(ix)
                if best is None or ub>best:bounds[H][ix]=ub
                if ub>=11952:full[H]+=1;survivors.append([ix,list(H)])
        print('board',board,'all exact-port compatible spectra',len(bounds),'retained by total weights',len(full),'surviving color/spectrum pairs',len(survivors),flush=True)
        print('remaining six-count',dict(sorted(Counter(h.count(6)for h in full).items())),'maximum weight',max((max(x.values())for x in bounds.values()),default=0),flush=True)
        results[board]={'survivors':survivors,'bounds':{' '.join(map(str,h)):max(s.values())for h,s in bounds.items()}}
    (here/'six_reciprocal_roles.json').write_text(json.dumps(results)+'\n')
    (here/'six_port_states.json').write_text(json.dumps(states)+'\n')
if __name__=='__main__':evaluate()
