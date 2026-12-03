"""Count every proper legal trace, including traces hitting the full core."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from functools import reduce
from operator import or_
import sys
p=Path(__file__).resolve().parent
data=(p/sys.argv[1]).read_text().splitlines()
unrooted=sys.argv[1].endswith('_types.txt')
types=Counter();maximum=0
for l in data:
 words=l.split()
 if unrooted:mass=int(words[0]);H=list(map(int,words[2:]))
 elif words and words[0]=='witness':mass=1;H=list(map(int,words[2:]))
 else:continue
 S=reduce(or_,H,0);pts=[j for j in range(S.bit_length())if S>>j&1]
 pairs=[(a&b,a^b)for a,b in combinations(H,2)];all_legal=Counter();transversal=Counter();c=0
 for k in (1,2,3):
  for t in combinations(pts,k):
   T=sum(1<<i for i in t)
   if any(T&u==u and not(T&v)for u,v in pairs):continue
   all_legal[k]+=1
   if all(T&e for e in H):transversal[k]+=1
   if k==3:c+=2-sum((e&T)==T for e in H)
 key=(tuple(all_legal[k]for k in (1,2,3)),tuple(transversal[k]for k in (1,2,3)),c)
 types[key]+=mass;maximum=max(maximum,c)
print('count',sum(types.values()),'profiles',len(types),'largest triple capacity',maximum)
for key,count in sorted(types.items()):print(key,count)
