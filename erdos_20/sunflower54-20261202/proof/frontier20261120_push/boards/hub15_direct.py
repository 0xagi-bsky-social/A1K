"""Independent hub marginal join by subdividing all eight cells of a single marginal."""
from local15_price import *
def direct(c):
 stars=list(map(int,(HERE.parent/'stars/eligible_15.txt').read_text().splitlines()[c].split()))
 hubs=[j for j in range(10) if sum(x>>j&1 for x in stars)>=5];K=sum(1<<i for i in hubs);assert len(hubs)==4
 own=[(r,[hubs.index(j) for j in hubs if r>>j&1]) for r in stars if r&K==r];assert len(own)==(4 if c==24 else 3)
 own.sort(key=lambda p:len(tables()[c,p[0]]));source,base=own[0];other=next(i for i in range(4) if i not in base)
 exp=[sum(1<<p for j,p in enumerate(base) if t>>j&1) for t in range(8)]
 def project(x,sites):return sum(1<<j for j,a in enumerate(sites) if x>>a&1)
 cross=[];allowed=[];look=[]
 for r,sites in own[1:]:
  tab=[(42-sum(row),*row) for row in tables()[c,r]]
  lookup=defaultdict(int)
  for j,entry in enumerate(tab):
   for bin0,v in enumerate(entry):lookup[bin0,v]|=1<<j
  lookup=dict(lookup);allowed.append((1<<len(tab))-1);look.append(lookup)
  omitted=next(i for i in base if i not in sites);cross.append([(t^1<<base.index(omitted),project(exp[t],sites),project(exp[t]|1<<other,sites)) for t in range(8)])
 counts=set()
 for raw in tables()[c,source]:
  total=(42-sum(raw),*raw);order=sorted(range(8),key=lambda j:total[j]);vals=[-1]*8
  def dfs(k,domains):
   if k==8:
    out=[0]*16
    for t in range(8):out[exp[t]]=vals[t];out[exp[t]|1<<other]=total[t]-vals[t]
    for mask in range(1,16):
     known=sum((project(y,hubs)&mask)==mask for y in stars)
     if known+sum(num for k,num in enumerate(out) if k&mask==mask)>(0,16,6,2,1)[mask.bit_count()]:return
    counts.add(tuple(out));return
   t=order[k]
   for ct in range(total[t]+1):
    nxt=domains[:];ok=True
    for j,peers in enumerate(cross):
     s,lo,hi=peers[t]
     if vals[s]<0:continue
     low=ct+vals[s];high=total[t]+total[s]-low
     nxt[j]&=look[j].get((lo,low),0)&look[j].get((hi,high),0)
     if not nxt[j]:ok=False;break
    if ok:vals[t]=ct;dfs(k+1,nxt);vals[t]=-1
  dfs(0,allowed[:])
 perms=set()
 for p in autos(stars):
  hs=tuple(hubs.index(p[j]) for j in hubs);perms.add(tuple(sum(1<<hs[i] for i in range(4) if j>>i&1) for j in range(16)))
 canon=sorted({min(tuple(v[i] for i in per) for per in perms) for v in counts})
 assert [list(v) for v in canon]==json.loads((HERE/f'hub15-{c}.json').read_text())
 print('INDEPENDENT HUB',c,len(counts),len(canon),flush=True)
if __name__=='__main__':
 for c in map(int,sys.argv[1:]):direct(c)
