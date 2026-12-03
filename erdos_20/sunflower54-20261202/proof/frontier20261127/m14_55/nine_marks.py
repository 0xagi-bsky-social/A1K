from itertools import combinations
from pathlib import Path
from collections import Counter
import sys,json
p=Path(__file__).resolve().parent;src=p.parents[1]/'frontier20261120_push/next/all_links.txt'
h=int(sys.argv[1]);out=[];K=-1
for l in src.open():
 d,*E=map(int,l.split())
 if d!=9:continue
 K+=1;ne=[sum((x&t).bit_count() for t in E if x!=t)-4 for x in E]
 if max(ne)>3:continue
 n=max(E).bit_length()
 for k in range(min(n,h)+1):
  for V in combinations(range(n),k):
   mask=sum(1<<a for a in V);sl=[(x&mask).bit_count()-q for x,q in zip(E,ne)]
   if min(sl)<0:continue
   site=[(i in V,sum((x>>i)&1 for x in E),min(s for x,s in zip(E,sl) if x>>i&1)) for i in range(n)]
   # The coordinate's global upper is fourteen if marked, thirteen otherwise; slack bounds how far a nonmaximum neighbor can fall below thirteen.
   out.append({'root':K,'edges':E,'strict':k,'use':n,'high':V,'slacks':sl,'weight':sum((6,3,2,3)[(x&t).bit_count()] for x in E for t in E),'neighbors':site})
print(h,'realizations',len(out),'roots',Counter(x['root'] for x in out),'min forced 13',min(sum(not a and s==0 for a,c,s in x['neighbors']) for x in out),flush=True)
if h==4:
 for z in out:print(z['root'],z['high'],z['slacks'],Counter(map(tuple,z['neighbors'])),flush=True)
(p/f'nine_marks_{h}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
