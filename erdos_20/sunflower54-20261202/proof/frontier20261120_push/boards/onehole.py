from markedstar import *
import subprocess
from itertools import permutations,product
def verify_shapes():
 src=HERE.parent/'stars/eligible_15.txt';p=[list(map(int,l.split())) for l in src.read_text().splitlines()]
 residual={i:list(f) for i,f in enumerate(p) if max(sum(not a&b for b in f) for a in f)<8};assert set(residual)=={24,29}
 src16=[15^(1<<j) for j in range(4)]+[(1<<h)|(1<<i)|(1<<j) for h in range(4) for i,j in combinations(range(4,7) if h<2 else range(7,10),2)]
 for i,omit in [(24,4),(29,0)]:
  a=src16[:omit]+src16[omit+1:];b=residual[i]
  ad=defaultdict(list);bd=defaultdict(list)
  for k in range(10):ad[sum(x>>k&1 for x in a)].append(k);bd[sum(x>>k&1 for x in b)].append(k)
  assert ad.keys()==bd.keys()
  for perm in product(*(permutations(bd[key]) for key in ad)):
   mp={x:y for key,t in zip(ad,perm) for x,y in zip(ad[key],t)}
   if {sum(1<<mp[k] for k in inds(r)) for r in a}==set(b):break
  else:raise AssertionError(i)
def run1(c,n,check,executable="/tmp/sf7-r15rev",compare=None):
 h,p,t=tagged(c,n);O=json.loads((HERE/f'R16-{c}-{n}.json').read_text());file=HERE/f'onehole-{c}-{n}.json'
 old=json.loads(file.read_text()) if check else None;receipt=[];total=0
 for o,ignore in O:
  s=o[0];site=1<<s;ad=[r for r in h+p if r&site];data=' '.join(map(str,[c,n,s,7,len(ad),*h,*ad]))+'\n'
  exterior=[r for r in p if not r&site]
  en=dict((a,sum(1<<j for j,y in enumerate(exterior) if not any(a!=q and a&q==a&y==q&y for q in h))) for a in ad)
  nfixed=15+sum(not r&site for r in h)
  res=subprocess.run([executable],input=data,text=True,capture_output=True,check=True)
  if compare is not None:
   independent=subprocess.run([compare],input=data,text=True,capture_output=True,check=True);assert independent.stdout==res.stdout
  lines=res.stdout.splitlines();assert list(map(int,lines[0].split()))==[c,n,s,len(lines)-1];un=0;sts=[]
  for j,z in enumerate(lines[1:]):
   f=list(map(int,z.split()));assert len(f)==15
   mask=(1<<len(exterior))-1
   for a in f:mask&=en[a]
   if nfixed+mask.bit_count()<57:u=nfixed+mask.bit_count();cert=None
   else:
    permitted=[exterior[a] for a in inds(mask)]
    y,cs,fixed=model(h,p,t,s,f,n,exception=False,allowed_extra=permitted)
    u,cert=upper([1]*len(y),cs,len(fixed),old[len(receipt)][1][j] if check else None)
   if u>=57:un+=1
   sts.append(cert)
  receipt.append([s,sts,un]);total+=len(sts)
  print(c,n,s,len(sts),'open',un,'cumulative',total,flush=True)
  if check:assert receipt[-1]==old[len(receipt)-1]
 if not check:file.write_text(json.dumps(receipt,separators=(',',':'))+'\n')
 print('DONE',c,n,total,sum(r[2] for r in receipt),flush=True)
if __name__=='__main__':
 verify_shapes()
 for z in sys.argv[2:]:c,n=map(int,z.split('/'));run1(c,n,sys.argv[1]=='check')
