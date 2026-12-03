"""Degree distributions after the two star-pair exclusions, for 27 rows on <=19 sites."""
from pathlib import Path
import json
from collections import Counter
found=[]
maxima={}
def visit(d,remaining,h):
    if d==2:
        if remaining:return
        v=sum(h)
        if not 13<=v<=19 or not 1<=h[8]<=3 or sum(h[3:7])<12:return
        s=sum(n*(i*i+2*(i*i//4)) for i,n in enumerate(h))
        maxima[v]=max(maxima.get(v,0),s)
        if s>=1026:found.append(dict(v=v,n=h[3:],score=s,min_nine=(1080-s+1)//2))
        return
    for k in range((3 if d==8 else remaining//d)+1):
        if k*d>remaining:continue
        a=h[:];a[d]=k;visit(d-1,remaining-d*k,a)
visit(8,108,[0]*9)
print('maxima',maxima,'surviving count',Counter(q['v'] for q in found))
print('at 18', [q for q in found if q['v']==18])
p=Path(__file__).resolve().parent
(p/'remaining_profiles.json').write_text(json.dumps(found,separators=(',',':'))+'\n')
