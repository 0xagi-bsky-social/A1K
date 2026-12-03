"""Find actual point permutations for all transfers and verify the cited named-fragment exclusions."""
from pathlib import Path
from functools import lru_cache
import json
from collections import Counter
p=Path(__file__).resolve().parent
physical=[list(map(int,l.split()[1:])) for l in (p.parents[1]/'frontier20261120_push/next/all_links.txt').open() if l.startswith('9 ')]
@lru_cache(None)
def source(t):return (p/'nine_inv_raw'/(t+'.raw')).read_text().splitlines()
@lru_cache(None)
def strict(q):
 d=p/q
 idx=json.loads((d/'index.json').read_text());ok={'isolated-pasch':set(idx['simple'])}
 for l in (d/'results.jsonl').open():
  v=json.loads(l)
  if v['closed']:
   assert idx['cases'][v['id']]==v['cases'];ok[v['id']]=set(v['cases'])
 prim=p/'nine_fullcore_ten'/d.name
 return ok,json.loads((prim/'origins.json').read_text())
def witness(R,x,y):
 n=len(x);edges=[tuple(v for v in range(n) if e>>v&1) for e in R];rows=set(R);deg=Counter(v for e in edges for v in e)
 code=[[sum(s in e and t in e for e in edges) for t in range(n)] for s in range(n)]
 allowed=[[j for j in range(n) if y[j]==x[i] and deg[i]==deg[j] and sorted(code[i])==sorted(code[j])] for i in range(n)]
 order=sorted(range(n),key=lambda i:(len(allowed[i]),-deg[i]));mp=[None]*n
 def dfs(k,U):
  if k==n:return set(sum(1<<mp[v] for v in e) for e in edges)==rows
  i=order[k]
  for j in allowed[i]:
   if U>>j&1 or any(code[i][s]!=code[j][mp[s]] for s in order[:k]):continue
   mp[i]=j
   if all(sum(1<<mp[v] for v in e) in rows for e in edges if all(mp[v]!=None for v in e)) and dfs(k+1,U|1<<j):return True
   mp[i]=None
  return False
 assert dfs(0,0)
 assert tuple(x)==tuple(y[i] for i in mp) and len(set(mp))==n
 return mp
for d in sorted(p.glob('four_9-9-9-9-10-10-12-12')):
 t=d.name.removeprefix('four_');closed=json.loads((d/'transferred_late.json').read_text());out={}
 for rep,(q,m,orig,idx,glob) in closed.items():
  ok,origins=strict(q);assert glob in ok[m] and origins[glob]==[orig,idx]
  j,*a=map(int,source(t)[int(rep)].split('|')[0].split());r,*b=map(int,source(orig)[idx].split('|')[0].split());assert j==r and len(a)==len(b)
  out[rep]=[q,m,orig,idx,glob,witness(physical[j],a,b)]
 (d/'transferred_late_permutations.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
 print(t,'verified rooted exclusion maps',len(out),flush=True)
