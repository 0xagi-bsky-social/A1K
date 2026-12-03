"""Glue the full q-star to the simultaneous convex hulls of its four pointed hub catalogues."""
from native_hubs import *
@cache
def projected(c,h,d,arr):
 patterns=set();known=None
 for m,q,pairs in arr:
  mp=dict(pairs);known=sum(1<<i for i in mp.values())
  f=catalogue(d)[m];ps=Counter()
  for r in f:
   if not(r>>q&1):ps[sum(1<<b for a,b in pairs if r>>a&1)]+=1
  patterns.add(tuple(sorted(ps.items())))
 assert known is not None
 return known,tuple(sorted(patterns))
def runjoin(c,binary,check):
 K,profiles,idx=native(c,binary,True);kpos=inds(K)
 easy=json.loads((HERE/f'hub15-prices-{c}-0.json').read_text());oldbase=json.loads((HERE/f'global15-{c}-18.json').read_text())
 ban=set()
 for (orb,x),(y,u,_) in zip(orbit_trace(c,18),oldbase['tests']):
  assert x==y
  if u<57:ban.update(orb)
 f,tr,base,rawcaps=model(c,18,forbidden=ban);file=HERE/f'hub15-joint-prices-{c}.json'
 old=json.loads(file.read_text()) if check else [];ledger=[];alive=0
 hubcols=[tuple((j,1) for j,t in enumerate(tr) if view(c,K,t)==m) for m in range(16)]
 for j,v in enumerate(profiles):
  if easy[j][0]<57:continue
  pats=[];caps=list(rawcaps);eq=list(base)
  for m,ct in enumerate(v):
   q=hubcols[m]
   for ix,_ in q:caps[ix]=min(caps[ix],ct)
   eq.append((q,ct));eq.append((tuple((ix,-1) for ix,_ in q),-ct))
  for i,h in enumerate(kpos):
   sig=tuple(n for jj,n in enumerate(v) if jj>>i&1)
   arr=idx.get((1<<i,sig),())
   if not arr:break
   deg=sum(bool(r>>h&1) for r in f)+sum(sig)
   pts,ps=projected(c,h,deg,tuple(sorted(arr)));pats.append(len(ps));cols=defaultdict(list)
   for ix,t in enumerate(tr):
    if t>>h&1:cols[t&pts].append((ix,1))
   weights=list(range(len(caps),len(caps)+len(ps)));caps.extend([1]*len(ps))
   eq.append((tuple((w,1) for w in weights),1));eq.append((tuple((w,-1) for w in weights),-1))
   for w,pt in zip(weights,ps):
    for m,sz in pt:cols[m].append((w,-sz))
   for row in cols.values():eq.append((tuple(row),0));eq.append((tuple((a,-s) for a,s in row),0))
  if len(pats)<4:row=[j,pats,None,-999]
  else:
   u,cert,solution=opt(range(len(caps)),eq,caps,old[len(ledger)][2] if check else None)
   row=[j,pats,cert,u+len(f)-4]
  if check:assert row==old[len(ledger)]
  ledger.append(row);alive+=row[-1]>=57
  if len(ledger)%20==0:print('four hub',c,len(ledger),'open',alive,flush=True)
 if not check:file.write_text(json.dumps(ledger,separators=(',',':'))+'\n')
 print('FOUR-HUB',c,len(ledger),alive,flush=True)
if __name__=='__main__':
 for c in map(int,sys.argv[3:]):runjoin(c,sys.argv[1],sys.argv[2]=='check')
