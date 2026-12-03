from itertools import combinations,product
from pathlib import Path
import json
p=Path(__file__).resolve().parent;blocks=[{i,i+5} for i in range(5)];fam=[frozenset(blocks[i]|{u,v}) for i in range(5) for u,v in product(sorted(blocks[(i+1)%5]),sorted(blocks[(i+2)%5]))];pairs=list(combinations(range(len(fam)),2));data=[];counts={}
for s in range(1,5):
 n=0
 for t in combinations(range(10),s):
  x=frozenset(t)
  if x in fam:continue
  a,b=next((i,j) for i,j in pairs if (fam[i]&fam[j])==(fam[i]&x)==(fam[j]&x));data.append([list(t),a,b]);n+=1
 counts[s]=n
assert sum(counts.values())==365
(p/'trace_receipt.json').write_text(json.dumps({'rows':[sorted(f) for f in fam],'counts':counts,'witnesses':data},separators=(',',':'))+'\n');print('blocked traces by size',counts)
