from pathlib import Path
from collections import Counter
import json
p=Path(__file__).resolve().parent
data=json.loads((p.parent/'low4/hereditary56_15_histograms.json').read_text())
profiles=[(int(k),v[:8])for k,options in data.items()for peak,v,_ in options if not peak and not v[8]]
for h in range(1,11):
 ns=[]
 def f(k,n,s,a):
  if k==15:
   if not n and not s:ns.append((*a,h))
   return
  for j in range(n+1):
   if j*k>s or k<=9 and j+sum(a)>5:break
   f(k+1,n-j,s-j*k,(*a,j))
 f(8,18-h,224-15*h,())
 remains=[];rows=[]
 for i,q in enumerate(ns):
  if not q[0]:remains.append(i);rows.append((i,[]));continue
  allowed=sorted(set(k for k,pr in profiles if all(a<=b for a,b in zip(pr,q))))
  if allowed:remains.append(i);rows.append((i,allowed))
 print('h',h,'inventories',len(ns),'no-eight inventory',sum(not a[0]for a in ns),'eligible with live eight roots',sum(bool(v)for _,v in rows),'rejected',len(ns)-len(remains),'retained',len(remains))
 (p/f'eight_inventory_h{h}.json').write_text(json.dumps(dict(remaining=remains,stars=rows))+'\n')
