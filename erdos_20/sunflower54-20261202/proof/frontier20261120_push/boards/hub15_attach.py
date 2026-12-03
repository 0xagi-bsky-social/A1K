"""Generate every literal completion at the cheapest eligible hub, modulo the free sites."""
from native_hubs import *
from itertools import chain
def extend(c,h,d,entries):
 pivot=10;hbit=1<<h
 core=tuple((1<<pivot)|r for r in map(int,(HERE.parent/'stars/eligible_15.txt').read_text().splitlines()[c].split()))
 out=set();least={};span=18;short=0
 for model,q,pairs in sorted(entries):
  f=catalogue(d)[model];partial=dict(pairs);partial[q]=pivot
  used=hbit|sum(1<<v for v in partial.values());old=tuple(i for i in range(pivot) if not(used>>i&1))
  left=tuple(j for j in range(max(f).bit_length()) if j not in partial);relevant=[t for t in f if not(t>>q&1)]
  # Collapse slot permutations that give identical labelled completions via a set.
  for vol in range(max(0,len(left)-7),min(len(left),len(old))+1):
   for named in combinations(left,vol):
    rest=[j for j in left if j not in named];base=partial|dict(zip(rest,range(11,11+len(rest))))
    for values in permutations(old,vol):
     mp=base|dict(zip(named,values));g=tuple(sorted(hbit|sum(1<<mp[i] for i in inds(t)) for t in relevant))
     if g in out:continue
     # Any potential sunflower in the union lies inside a full star: two of its
     # three rows share one of the central points, so the third must also use it.
     fixed=core+g
     if any(sum((u&t).bit_count()>=2 for t in fixed)>14 for u in fixed):continue
     out.add(g)
 return sorted(out)
def choose(c,binary):
 K,vs,idx=native(c,binary,True);holes=json.loads((HERE/f'hub15-prices-{c}-0.json').read_text());live={i for i,(v,b) in enumerate(holes) if v>=57}
 shifts=inds(K);cases=[];cache={}
 for j in sorted(live):
  v=vs[j];allh=[]
  for i in range(4):
   s=tuple(n for k,n in enumerate(v) if k>>i&1);b=idx.get((1<<i,s),())
   if not b:allh=[];break
   allh.append((len(b),i,s))
  if not allh:cases.append([j,None,[]]);continue
  cnt,i,s=min(allh);h=shifts[i];code=(h,s)
  if code not in cache:
   f=list(map(int,(HERE.parent/'stars/eligible_15.txt').read_text().splitlines()[c].split()))
   d=sum(s)+sum(x>>h&1 for x in f);cache[code]=extend(c,h,d,idx[1<<i,s]);print('placed',c,j,h,d,cnt,len(cache[code]),flush=True)
  cases.append([j,h,cache[code]])
 return cases
if __name__=='__main__':
 for c in map(int,sys.argv[2:]):
  cs=choose(c,sys.argv[1]);file=HERE/f'hub15-attached-{c}.json';file.write_text(json.dumps(cs,separators=(',',':'))+'\n')
  print('PLACED',c,len(cs),sum(bool(l) for j,h,l in cs),sum(len(l) for j,h,l in cs),flush=True)
