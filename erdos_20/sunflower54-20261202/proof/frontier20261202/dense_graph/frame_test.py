"""Fast exact disjoint-count feasibility for each recorded exceptional eighteen-neighborhood."""
from pathlib import Path
from itertools import combinations
import sys
p=Path(__file__).resolve().parent
def test(v,d):
 opts=[sum(1<<i for i in t) for t in combinations(range(v-1),4)]
 closed=0;surv=[]
 for ix,l in enumerate((p/f'frames_{v}_{d}.txt').read_text().splitlines()):
  root,R,*others=map(int,l.split());fixed=[R,*others];w=55-len(fixed);terminal=(1<<len(fixed))-1
  assert len(set(fixed))==len(fixed) and all(row.bit_count()==4 for row in fixed)
  req=[(18 if i==0 else 19)-sum(not(x&y) for y in fixed) for i,x in enumerate(fixed)]
  if any(not 0<=a<=w for a in req):closed+=1;continue
  block=[(a&b,a^b) for a,b in combinations(fixed,2)]
  allowed=[x for x in opts if x&R and x not in fixed and not any(x&a==a and not(x&b) for a,b in block)]
  while len(allowed)>=w:
   old=len(allowed);bad=False
   for i,F in enumerate(fixed):
    miss=[t for t in allowed if not(t&F)];m=len(miss)
    if m<req[i] or len(allowed)-m<w-req[i]:bad=True;break
    if not req[i]:allowed=[t for t in allowed if t&F]
    if req[i]==w:allowed=miss
   if bad:break
   eligible=[]
   for t in allowed:
    debt=19-sum(not(t&f) for f in fixed)
    if 0<=debt<=w-1:
     dm=sum(not(t&x) for x in allowed)
     if dm>=debt and len(allowed)-dm>=w-debt:eligible.append(t)
   allowed=eligible
   if len(allowed)==old:surv.append((ix,len(allowed)));break
  if not surv or surv[-1][0]!=ix:closed+=1
 print(v,d,'frames',ix+1,'directly closed',closed,'retained',len(surv),flush=True)
 (p/f'open_{v}_{d}.txt').write_text(''.join(f'{i} {n}\n' for i,n in surv))
if __name__=='__main__':
 for v,d in ((17,15),(18,16),(18,15)):test(v,d)
