"""Test local eight-links under the hypothesis that no two degree-fifteen neighbors share a marked row."""
import inspect,sys
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
from six_reciprocal_roles import rs,here
board=int(sys.argv[1]);assert board in (17,18)
targets={int(l.split()[0])for l in (here/f'eight_initial{board}.txt').open() if l.split()[2]!='0'}
raw=inspect.getsource(rs.run)
raw=raw.replace('        u=sorted','        if sorted(ds)[:2] and sum(sorted(ds)[:2])<19 or ds.count(15)>1:continue\n        u=sorted')
a=raw.index('    from functools import lru_cache');b=raw.index('    live=[]',a)
raw=raw[:a]+'''    from itertools import combinations
    prefixes=set()
    for degree,word in donors:
        for i in range(1,len(word)+1):
            for subset in combinations(word,i):prefixes.add((degree,len(word),subset))
    def starts(degree,c,slots):return (degree,c,slots) in prefixes
    @cache
    def triples(low,tags):
        valid=set()
        for q in rows[low]:
            total=(A[low]+sum(A[i] for i in q))//3;assign=[]
            for tag,t in zip(tags,q):
                reciprocal=4*(total-A[low])+tag%4
                if total-A[t]!=tag//4 or reciprocal not in T[t][1:]:break
                assign.append((t,reciprocal))
            else:valid.add(tuple(assign))
        return sorted(valid)
'''+raw[b:]
a=raw.index('        multiplicity=Counter');b=raw.index("    print('members'",a)
raw=raw[:a]+'''        if idx not in targets:continue
        multiplicity=Counter(v for e in K for v in coordinates(e));tables=[];sites=[]
        for low,marks in marked(K):
            vs=tuple(marks);sites.append(vs)
            tables.append(triples(low,tuple(marks[v] for v in vs)))
        if not all(tables):
            record(idx,0,0);continue
        process(idx,K,sites,tables,multiplicity,starts)
'''
done=Counter()
def record(idx,r,nodes):
    done[r]+=1;out.write(f'{idx} {r} {nodes}\n');out.flush()
    if sum(done.values())%50==0:print('board',board,'checked',sum(done.values()),'by status',dict(done),flush=True)
def process(idx,K,sites,tables,mult,starts):
    nodes=0
    def go(unseen,word):
        nonlocal nodes
        nodes+=1
        if nodes>4000:return 2
        deg=8+sum(d for d,w in word.values());surplus=board-1-len(word)
        if deg+8*surplus>220 or deg+15*surplus<220:return 0
        if not unseen:return 1
        best=None
        for j in unseen:
            options=[]
            for pat in tables[j]:
                new=[]
                for v,(t,c) in zip(sites[j],pat):
                    d=rs.D[t]
                    if v in word:
                        old,ports=word[v]
                        if old!=d:break
                    else:ports=()
                    ext=tuple(sorted((*ports,(t,c))))
                    if not starts(d,mult[v],ext):break
                    new.append((v,(d,ext)))
                else:options.append(new)
            if not options:return 0
            if best is None or len(options)<len(best[1]):best=(j,options)
        j,options=best;nxt=tuple(k for k in unseen if k!=j)
        for update in options:
            y=word.copy();y.update(update);r=go(nxt,y)
            if r:return r
        return 0
    ans=go(tuple(range(8)),{});record(idx,ans,nodes)
with (here/f'eight_nonadj{board}.txt').open('w') as out:
    space=dict(rs.__dict__,targets=targets,process=process,record=record,cache=cache)
    exec(raw,space);space['run'](55,15,8,60,1)
print('board',board,'final',dict(done),'target',len(targets),flush=True)
