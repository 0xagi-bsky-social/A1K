"""Reconstruct directed row flags, two-row donor compatibility and low star flags from literal triples."""
from pathlib import Path
from collections import defaultdict
p=Path(__file__).resolve().parent
s=(p/'nine_independent_cached.py').read_text().split('rules=')[0]
a=s.index('  ms=[]');b=s.index(' words=defaultdict',a);s=s[:a]+'  raw[jj]=(E,cost);lo[jj]=[]\n'+s[b:]
ns={'__file__':str(p/'nine_independent_cached.py')};import sys
sys.argv=['nine_inv_raw_inputs','10'];exec(s,ns)
out=p/'nine_inv_raw';out.mkdir(exist_ok=True)
roles=set()
for (d,c),R in ns['point_opts'].items():
 for e in R:roles.add((c,*e))
for _,_,a,b in ns['joint']:roles.add(a);roles.add(b)
ids={v:i for i,v in enumerate(sorted(roles))}
with (out/'donors.txt').open('w') as f:
 for (d,c),R in ns['point_opts'].items():
  for e in R:
   z=(c,*e);print(d,ids[z],*z,file=f)
with (out/'mates.txt').open('w') as f:
 for d,n,a,b in sorted(ns['joint']):print(d,n,ids[a],ids[b],file=f)
with (out/'anchors.txt').open('w') as f:
 for j,(E,C) in sorted(ns['raw'].items()):
  print(j,*(v for i,(b,u,q) in enumerate(ns['lo'][j]) for v in (E[i],C[i],b,u,*q)),file=f)
print(len(roles),'donor roles',len(ns['joint']),'two-row agreements',len(ns['raw']),'low shapes')
