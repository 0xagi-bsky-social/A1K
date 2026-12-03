"""Enumerate all site-degree words by cardinality and first moment, independently of the transport census."""
from pathlib import Path
from collections import Counter
import json
O=Path(__file__).resolve().parent/'edge17';U=[288,359,442,533,636,741,858,981,1116];all_words=[]
def rec(d,remaining,total,word,weight):
    if d==16:
        if remaining in (0,1) and total==16*remaining:all_words.append([weight+U[-1]*remaining,[0,0,*word,remaining]])
        return
    for c in range(remaining+1):
        rest=remaining-c;mass=total-d*c
        if (d+1)*rest<=mass<=16*rest:rec(d+1,rest,mass,word+[c],weight+U[d-8]*c)
rec(8,17,228,[],0);bounds={tuple(n):b for b,n in json.loads((O/'bounds.json').read_text())if not(n[0]or n[1])};assert {tuple(n)for w,n in all_words}==set(bounds);last=[]
for w,n in all_words:
    m=min(100000*w,bounds[tuple(n)]);
    if m>=13680*100000:last.append([m,n]);
expect=json.loads((O/'max18_inventory.json').read_text());assert sorted(last)==sorted(expect) and len(last)==794
print('unfiltered degree words',len(all_words),'raw U at 13680',sum(w>=13680 for w,n in all_words),'after 139 signed recostings',len(last),'all rows match',flush=True)
(O/'simple858.json').write_text(json.dumps(sorted((p for p in all_words if p[0]>=13680),reverse=True),separators=(',',':'))+'\n')
