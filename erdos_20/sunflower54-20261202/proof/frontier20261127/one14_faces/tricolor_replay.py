"""Check every high-root portfolio using only the independently rebuilt pair tables and integers."""
from pathlib import Path
import json,gzip,sys
from itertools import combinations,product,permutations
from collections import Counter,defaultdict
p=Path(__file__).resolve().parent;data=p/'h62';root=defaultdict(dict);ordinary={}
for l in (data/'exact_partition_rebuilt.txt').open():
 side,d,w,*gs=map(int,l.split())
 if side:
  vec=tuple(sorted(gs));root[d][vec]=max(root[d].get(vec,0),w)
 elif len(gs)<=3:
  signatures=permutations(tuple(gs)+(-1,)*(3-len(gs)))
  for v in signatures:ordinary[v]=max(ordinary.get(v,0),w)
def check(ds):
 n=sum(ds);filename=data/('tricolor_'+'_'.join(map(str,ds))+'.jsonl')
 cases=set()
 for rs in product(*(root[d] for d in ds)):
  canonical=tuple(y for d in sorted(set(ds),reverse=True) for y in sorted(r for r,e in zip(rs,ds) if e==d));cases.add(canonical)
 given={tuple(tuple(z) for z in d['roots']):d for line in filename.open() if (d:=json.loads(line))}
 assert set(given)==cases
 min_margin=None;open_cases=[]
 for R,d in given.items():
  m=[Counter(r) for r in R];size=sum(map(len,R));tags=[(j,t) for j in range(3) for t in sorted(m[j])];pi=dict(zip(tags,d['price']));goal=d['scale']*6*n*(n-19)
  assert d['required']==goal
  score0=sum(root[j][r] for j,r in zip(ds,R));assert score0==d['w']
  rhs=sum(m[i][t]*value for (i,t),value in pi.items())
  excess=0
  for v,w in ordinary.items():
   if any(t!=-1 and (i,t) not in pi for i,t in enumerate(v)):continue
   spare=d['scale']*w-sum(pi[i,t] for i,t in enumerate(v) if t!=-1);excess=max(excess,spare)
  upper=d['scale']*score0+rhs+size*excess
  assert upper==d['upper'] and excess==d['excess'] and d['closed']==(upper<goal)
  if upper>=goal:open_cases.append(R)
  else:min_margin=goal-upper if min_margin is None else min(min_margin,goal-upper)
 return {'profiles':len(cases),'minimum_strict_integer_margin':min_margin,'open':open_cases}
if __name__=='__main__':
 profiles=[tuple(map(int,x.split(','))) for x in sys.argv[1:]];out={','.join(map(str,s)):check(s) for s in profiles}
 (data/f'tricolor_verified_{sum(profiles[0])}.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print({k:(v['profiles'],v['minimum_strict_integer_margin'],len(v['open'])) for k,v in out.items()})
