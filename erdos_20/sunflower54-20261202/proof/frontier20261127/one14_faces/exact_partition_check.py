"""Evaluate all stored graph prices and solve the two finite integer incidence knapsacks exactly."""
import json,hashlib
from pathlib import Path
p=Path(__file__).resolve().parent
a=p/'h62/exact_partition.txt';b=p/'h62/exact_partition_rebuilt.txt'
assert a.read_bytes()==b.read_bytes()
records=[list(map(int,s.split())) for s in b.open()];allprices=json.loads((p/'h62/exact_partition_prices.json').read_text());verified={}
for key,price in allprices.items():
 n,h=map(int,key.split('_'));scale=price['scale'];pi=price['pi'];maxima=[{},{}]
 for shore,d,W,*graph in records:
  if d>h:continue
  cost=scale*W+(2*shore-1)*sum(pi[t] for t in graph)
  maxima[shore][d]=max(cost,maxima[shore].get(d,-10**60))
 assert maxima==[{int(d):c for d,c in m.items()} for m in price['caps']]
 def by_degree(cap,total):
  table={0:0}
  for d,c in sorted(cap.items()):
   q=dict(table)
   for prev,w in table.items():
    for mult in range(1,(total-prev)//d+1):
     v=prev+mult*d;q[v]=max(q.get(v,-10**80),w+mult*c)
   table=q
  return table[total]
 total=by_degree(maxima[0],3*n)+by_degree(maxima[1],n-h)+maxima[1][h]
 assert total==price['upper']<price['required']
 verified[key]=[total,price['required']]
out={'pattern_count':len(records),'pair_graph_types':max(max(s[3:],default=-1) for s in records)+1,
     'data_sha256':hashlib.sha256(a.read_bytes()).hexdigest(),'integer_upper_and_required_by_N_peak':verified}
(p/'h62/exact_partition_verified.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
