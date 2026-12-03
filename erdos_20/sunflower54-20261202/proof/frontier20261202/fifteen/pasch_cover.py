"""Build an adjacent 15/13 pair cover of the exceptional Pasch component at an eight-site."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations
from pathlib import Path
import json,sys
import seven_high_pairs as base
from six_reciprocal_roles import here,rs,shapes
K=shapes[8][6940][:4]
roles=defaultdict(list)
for d in (12,13,14,15):
    for index,L in enumerate(shapes[d]):
        raw=list(rs.marked(L))
        for j in range(max(L).bit_length()):
            b=1<<j
            m=tuple(sorted((t,marks[b])for t,marks in raw if b in marks))
            if len(m)==2:roles[m].append((d,index,j))
@cache
def endpoint(y,z,word):
    result=defaultdict(set);g=base.graph(K,y)
    common=sorted({i for e in K if e>>y&1 and e>>z&1 for i in base.vertices(e)if i not in (y,z)})
    for d,t,x in roles[word]:
        L=shapes[d][t]
        for coding in base.isom(g,base.graph(L,x)):
            m=dict(coding);site=m[z]
            code=base.canonical(base.graph(L,site),(x,*(m[j]for j in common)))
            result[code].add((d,t,site))
    return result
@cache
def choices(y,z,py,pz):
    a,b=endpoint(y,z,py),endpoint(z,y,pz)
    return {(x[1],x[2],u[0],u[1],u[2])for g in a.keys()&b.keys()for x in a[g]for u in b[g]}
def run(v):
    states=[json.loads(l)for l in (here/f'pasch_eight_{v}.jsonl').open()]
    clauses=[]
    for s in states:
        s={x.bit_length()-1:tuple(map(tuple,w))for x,w in s};local=[]
        for y,py in s.items():
            if rs.D[py[0][0]]!=15:continue
            for z,pz in s.items():
                if rs.D[pz[0][0]]!=13 or not any(e>>y&1 and e>>z&1 for e in K):continue
                local.append(choices(y,z,py,pz))
        assert local;clauses.append(local)
    kept=set();sizes=Counter()
    for cy in sorted(clauses,key=lambda c:min(map(len,c))):
        use=min(cy,key=lambda v:(len(v-kept),len(v),sorted(v)));kept|=use;sizes[len(use)]+=1
    print('sites',v,'half assignments',len(clauses),'literal pairs',len(kept),'unmarked',len({(a,d,b)for a,i,d,b,j in kept}),'chosen sizes',sizes,flush=True)
    (here/f'pasch_cover{v}.txt').write_text(''.join(' '.join(map(str,q))+'\n'for q in sorted(kept)))
if __name__=='__main__':run(int(sys.argv[1]))
