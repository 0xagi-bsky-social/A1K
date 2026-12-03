"""Independently price a full marked four-star, a disjointness-twenty root and its whole shore."""
from itertools import combinations,permutations
from collections import Counter,defaultdict
from pathlib import Path
from functools import cache
import json,sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'stars'))
from star_autos import autos
sys.path.insert(0,str(ROOT.parent/'dense'))
from face import rowcuts,append_cuts,opt
def mask(a):return sum(1<<i for i in a)
def sites(r):return [j for j in range(r.bit_length()) if r>>j&1]
@cache
def center(d,m):return tuple(map(int,(ROOT.parent/'stars'/f'eligible_{d}.txt').read_text().splitlines()[m].split()))
def orbit_record(d,m,r,H):
    fs=center(d,m);s=max(fs).bit_length();vs=(r,*H);board=(1<<s)-1
    named={v&board for v in vs};tail={v&~board for v in vs};out=set()
    imt=set()
    for im in permutations(range(s,17)):
        tm={a:mask(im[j-s] for j in sites(a)) for a in tail};imt.add(tuple(tm[v&~board] for v in vs))
    ims=set()
    for im in autos(fs):
        tm={a:mask(im[j] for j in sites(a)) for a in named};ims.add(tuple(tm[v&board] for v in vs))
    for left in ims:
        for right in imt:
            z=[a|b for a,b in zip(left,right)]
            out.add((d,m,z[0],tuple(sorted(z[1:]))))
    return out
@cache
def generation(d,m):
    fs=center(d,m);full=autos(fs);s=max(fs).bit_length();identity=tuple(range(s));seen={identity};gens=[]
    for prm in full:
        if prm in seen:continue
        gens.append(prm);active=list(seen)
        for u in active:
            for g in gens:
                v=tuple(g[i] for i in u)
                if v not in seen:seen.add(v);active.append(v)
    assert set(full)==seen
    maps=[]
    for p in gens:maps.append(p+tuple(range(s,17)))
    for i in range(s,16):
        pp=list(range(17));pp[i],pp[i+1]=pp[i+1],pp[i];maps.append(tuple(pp))
    return tuple(maps)
@cache
def image4(g,r):return mask(g[i] for i in sites(r))
def catalogue(file):
    raw=set()
    for line in (ROOT/file).read_text().splitlines():
        d,m,r,k,*H=map(int,line.split());assert len(H)==20-k
        raw.add((d,m,r,tuple(sorted(H))))
    rem=set(raw);reps=[]
    for obj in sorted(raw):
        if obj not in rem:continue
        reps.append(obj);rem.remove(obj);active=[obj];d,m,_,_=obj;gens=generation(d,m)
        for _,_,r,H in active:
            for g in gens:
                nd=(d,m,image4(g,r),tuple(sorted(image4(g,h) for h in H)))
                assert nd in raw
                if nd in rem:rem.remove(nd);active.append(nd)
    assert not rem
    return reps,len(raw)
def build(d,m,r,H,actual=False,complete=True):
    f=[(1<<17)|z for z in center(d,m)]
    if r not in f:f.append(r)
    f.extend(H)
    shore=[a for a in f if not a&r]
    assert (not complete or len(shore)==20) and all(a&b for a,b in combinations(shore,2))
    fg=[(a,b,a&b) for a,b in combinations(f,2)]
    R=[]
    for pts in combinations(range(17),4):
        t=mask(pts)
        if t in f or complete and (not t&r or all(t&a for a in shore)):continue
        if any((t&a)==u==(t&b) for a,b,u in fg):continue
        R.append(t)
    caps=[1]*len(R);eq={}
    def add(v,c):
        w=tuple(v);eq[w]=min(eq.get(w,c),c)
    for k,upper in [(1,15 if d==16 else 16),(2,6),(3,2)]:
        for pts in combinations(range(17),k):
            z=mask(pts);u=sum(sub&z==z for sub in f);ii=[j for j,t in enumerate(R) if t&z==z]
            add(((j,1) for j in ii),upper-u)
            if k==1 and (actual or u):add(((j,-1) for j in ii),u-6)
    for a in f:
        counts=Counter(t&a for t in f if t!=a);groups=defaultdict(list)
        for j,t in enumerate(R):groups[t&a].append(j)
        for z in groups.keys()|counts.keys()|{0}:
            add(((i,1) for i in groups[z]),(20,8,3,1)[z.bit_count()]-counts[z])
        add(((i,-1) for i in groups[0]),counts[0]-(20 if a==r and not complete else 13))
        add(((i,1) for i,t in enumerate(R) if (t&a).bit_count()>=2),14-sum((a&b).bit_count()>=2 for b in f))
    eq=list(eq.items());rowcuts(f,R,eq,17 if d==16 else None)
    return R,eq,caps,57-len(f)
def main(source,mode):
    reps,raw=catalogue(source+'.txt');print('labelled',raw,'distinct marked orbits',len(reps),flush=True)
    out=[];dest=ROOT/(source+'_prices.json');old=json.loads(dest.read_text()) if mode=='check' else None
    for i,(d,m,r,H) in enumerate(reps):
        R,eq,caps,need=build(d,m,r,H);dual=(old[i]['dual'] if old is not None else None)
        upper,pr,_=opt(R,eq,caps,dual)
        z=dict(degree=d,model=m,root=r,shore=H,need=need,variables=len(R),inequalities=len(eq),upper=upper,dual=pr)
        if mode=='check':assert json.loads(json.dumps(z))==old[i]
        out.append(z);print(i,d,m,r,len(R),need,upper,flush=True)
    if mode!='check':dest.write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1],sys.argv[2])
