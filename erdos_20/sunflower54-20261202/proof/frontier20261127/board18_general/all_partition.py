"""Price root token pairs relative to a whole-row reference at every exact row deficit."""
import runpy,sys
from pathlib import Path
import numpy as np
p=Path(__file__).resolve().parent;D=int(sys.argv[1]);strength=int(sys.argv[2]);cut=int(sys.argv[3]);setmask=int(sys.argv[4]) if len(sys.argv)>4 else 0
sys.argv=sys.argv[:4]
data=runpy.run_path(str(p/'anchor_price_domain.py'));rows,z,score,W,H,scale,T=(data[k] for k in ('rows','z','score','W','H','scale','T'))
delta=score[rows].sum(1)//6-37;charge=z[rows].sum(1);minD=10;maxD={14:16,15:52,16:60,17:32}[D];use=delta<=maxD
rows=rows[use];charge=charge[use];delta=delta[use];available=[int(x)for x in np.unique(delta)]
if setmask:available=[x for x in available if setmask>>x&1]
B={x:int(charge[delta==x].max()) for x in available};base=B[0];tail=[x for x in available if x]
# A separate dimension records whether a row has deficit >=2.
# Omitting that requirement still gives a valid upper bound; our default
# includes every possible partition, even a purely 19/20-disjoint family.
bad=-10**17
dp=[bad]*(maxD+1); dp[0]=0
for row in range(56):
    nxt=[bad]*(maxD+1)
    for t,cur in enumerate(dp):
        if cur==bad:continue
        for j,price in B.items():
            if t+j<=maxD:nxt[t+j]=max(nxt[t+j],cur+price)
    dp=nxt
M={t:dp[t] for t in range(minD,maxD+1,2) if dp[t]!=bad}
loc=p/f'all_partition_D{D}_{setmask}';loc.with_suffix('.margins').write_text(''.join(f'{d} {v}\n' for d,v in M.items()))
use=np.isin(delta,available);rows=rows[use];delta=delta[use];charge=charge[use]
w=charge-np.array([B[int(k)] for k in delta],dtype='int64');pair=np.full((len(T),len(T)),-10**16,dtype='int64')
for a in range(4):
 for b in range(4):
  if a!=b:np.maximum.at(pair,(rows[:,a],rows[:,b]),w)
ii,jj=np.where(pair>-10**16)
with loc.with_suffix('.txt').open('w') as f:
 print(scale,W,H,0,len(T),len(ii),file=f)
 for t,price in zip(T,z):print(*t,int(price),file=f)
 for i,j in zip(ii,jj):print(i,j,pair[i,j],file=f)
print('per deficit row prices',B,'aggregate maxima',M)
