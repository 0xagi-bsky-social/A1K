"""Seventeen-site point-degree inventories with no row disjoint from nineteen others."""
from pathlib import Path
from collections import Counter
from subprocess import run
import json,sys
P=Path(__file__).resolve().parent;D=P.parent/'density';sys.path.insert(0,str(D))
import verify_transport as V
from profile_transport import low_price
V.BOARD=17; V.TARGET=0
out=P/'edge17';out.mkdir(exist_ok=True)
ns=[list(n[6:]) for n in V.profiles() if n[16]<=1]
# A raw target of zero enumerates more profiles than the ordinary floor-gated census.
bank=json.loads((D/'board_18/fair_13536_rays.json').read_text());ws=list(dict.fromkeys(tuple(w) for n,s,w,b in bank));assert len(ws)==100
raws=[tuple(map(int,l.split()))for l in (D/'board_18/renewed_rays.txt').read_text().splitlines()];ws=list(dict.fromkeys(ws+raws));assert all(w[-1]==100000 and min(w[24:28])>=0 for w in ws)
gr=sorted({(n[-1],*n[:4],sum(n[4:])) for n in ns});assert all(sum(u[1:5])<=7 for u in gr)
(out/'inventories.txt').write_text(''.join(' '.join(map(str,r))+'\n'for r in gr));(out/'rays.txt').write_text(''.join(' '.join(map(str,r))+'\n'for r in ws));sm=out/'marked_sites.txt'
if not sm.exists():sm.symlink_to(D/'marked_sites.txt')
run(['c++','-O3','-std=c++20',str(D/'mark_caps.cpp'),'-o',str(out/'cost')],check=True)
with (out/'caps.txt').open('w')as data:run([str(out/'cost'),'rays.txt'],cwd=out,stdout=data,stderr=-3,check=True)
caps={}
for l in (out/'caps.txt').read_text().splitlines():
    if not l.startswith('#'):
        d,s,*v=map(int,l.split());caps[d,s,tuple(v[:4]),v[4]]=v[5:]
results=[]
for n in ns:
    l=tuple(n[:4]);h=sum(n[4:]);s=n[-1];scores=[0]*len(ws)
    for g,z in enumerate(n[4:10]+[s,n[-1]-s],10):
        if z:
            for j,p in enumerate(caps[g,s,l,h]):scores[j]+=z*p
    for m,z in enumerate(l,6):
        if not z:continue
        a=tuple(sum(n[max(10,18+c-m)-6:]) for c in range(1,7))
        for j,w in enumerate(ws):
            p=low_price(m,w,a);scores[j]+=z*(p if p is not None else -10**18)
    results.append([min(scores),n]);
results.sort(reverse=True);(out/'bounds.json').write_text(json.dumps(results,separators=(',',':'))+'\n')
for t in [513,510,506,502,498,494,490,484,480,475]:
 q=(19836-12*t)*100000;print('edge maximum',t,'moment minimum',q//100000,'uncolored inventories',sum(b>=q for b,n in results), 'of',len(results),flush=True)
print('root shapes',len(gr),'rays',len(ws),'maximum',results[0],flush=True)
