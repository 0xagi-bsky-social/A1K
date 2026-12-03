"""Two-row necessary moment system for an arbitrary exceptional sixteen-link."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations,permutations,product
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'dense'))
from price_sparse import solve
sys.path.insert(0,str(HERE.parents[1]/'frontier20261107/research/target56/mitchell_next/linear'))
from moments import verify
def mask(q):return sum(1<<i for i in q)
def produce(n,actual,degree=16,model=-1,basic=False,overlap=20):
    p=1<<10
    full=[p|mask(q) for q in combinations(range(4),3)]+[p|1<<a|mask(q) for a in range(4) for q in combinations(range(4,7) if a<2 else range(7,10),2)]
    from star_autos import autos
    hubs=(1,2,4,8) if model<0 and not basic else ()
    if model>=0:
        rows=list(map(int,(HERE/f'eligible_{degree}.txt').read_text().splitlines()[model].split()))
        span=max(rows).bit_length();p=1<<span;full=[p|m for m in rows]
        if span>=n:raise ValueError('root cannot fit')
        assert not(degree==16 and sum(not (a&b) for a,b in combinations(rows,2))==48), 'use the independent exceptional-root test'
    else:span=10;rows=[r^p for r in full]
    tail=((1<<n)-1)^((p<<1)-1)
    pool=[mask(q) for q in combinations(list(range(span))+list(range(span+1,n)),4)]
    name=[x&(p-1) for x in pool];keyset=sorted(set(name));perms=[]
    for perm in autos(rows):
        perm_images={}
        for m in keyset:
            v=m;w=0
            while v:bit=v&-v;w|=1<<perm[bit.bit_length()-1];v-=bit
            perm_images[m]=w
        perms.append(perm_images)
    orbit={};reps={}
    for j,z in enumerate(name):
        if z in orbit:continue
        i=len(reps);reps[i]=j
        for im in perms:orbit[im[z]]=i
    mult=Counter(orbit[z] for z in name);pairs={};pairorbits={};cs={}
    def pair(a,b,r):
        xy=(min(a,b),max(a,b))
        if xy not in pairorbits:
            index=len(pairorbits)+1
            for im in perms:
                u,v=im[a],im[b];pairorbits[min(u,v),max(u,v)]=index
        ky=pairorbits[xy],r
        return pairs.setdefault(ky,len(reps)+len(pairs))
    def add(d,b,cond):
        d=Counter(d)
        if cond is not None:d[cond]-=b;b=0
        key=tuple(sorted((i,v) for i,v in d.items() if v))
        if key or b<0:cs[key]=min(cs.get(key,b),b)
    def local(f,ys,vv,cond):
        s=Counter(vv);add(s,57-len(f),cond);add({i:-v for i,v in s.items()},len(f)-57,cond)
        subsets=defaultdict(Counter);fibers=[defaultdict(Counter) for r in f]
        for y,v in zip(ys,vv):
            u=(y-1)&y
            while u:subsets[u][v]+=1;u=(u-1)&y
            for j,r in enumerate(f):fibers[j][r&y][v]+=1
        for z,w in subsets.items():
            cnt=sum(r&z==z for r in f)
            cap=(0,(15 if model>=0 and degree==16 else 16),6,2)[z.bit_count()] if z not in hubs else 14
            add(w,cap-cnt,cond)
            if z.bit_count()==1 and (actual or cnt):add({i:-v for i,v in w.items()},cnt-6,cond)
        for j,r in enumerate(f):
            used=Counter(x&r for x in f if x!=r)
            for t in fibers[j].keys()|used.keys()|{0}:
                q=fibers[j][t];add(q,(20,8,3,1)[t.bit_count()]-used[t],cond)
                if t==0:add({i:-v for i,v in q.items()},used[t]-13,cond)
            pairhits=Counter();triphits=Counter()
            for t,g in fibers[j].items():
                if t.bit_count()>=2:pairhits.update(g)
                if t.bit_count()==3:triphits.update(g)
            if not basic:add(pairhits,overlap-sum((x&r).bit_count()>=2 for x in f),cond)
            if overlap<20:
                order=[b for b in range(n) if r>>b&1]
                for width,low in ((2,18),(3,29)):
                    for part in combinations(order,width):
                        z=mask(part);grp=Counter()
                        for t,g in fibers[j].items():
                            if t&z:grp.update(g)
                        add({k:-v for k,v in grp.items()},sum(bool(x&z) for x in f)-low,cond)
                for b in order:
                    bit=1<<b;score=Counter()
                    for t,g in fibers[j].items():
                        if t&bit:score.update(g)
                        if t==bit:score.update(g)
                    used_score=sum(int(bool(x&bit))+int((x&r)==bit) for x in f)
                    unique=p if degree==16 else None
                    high_score=24 if unique in (None,bit) else 23
                    add(score,high_score-used_score,cond)
                    other=69+int(unique is None or (unique!=bit and bool(r&unique)))
                    rhs=used_score+other-76-sum((x&r).bit_count()==3 for x in f)
                    dff=triphits.copy();dff.subtract(score);add(dff,rhs,cond)
        if cond is not None:
            for v in s:add({v:1,cond:-1},0,None)
    local(full,pool,[orbit[z] for z in name],None)
    dis=Counter();triple=Counter()
    for x,z in zip(pool,name):
        dis[orbit[z]]+=2*sum(not x&r for r in full);triple[orbit[z]]+=2*sum((x&r).bit_count()==3 for r in full)
    for oid,j in reps.items():
        r=pool[j];z=name[j];nums=[];ys=[]
        for y,w in zip(pool,name):
            if y==r or any((x&(y|r))==(y&r) for x in full):continue
            v=pair(z,w,(y&r&tail).bit_count());ys.append(y);nums.append(v)
            if not y&r:dis[v]+=mult[oid]
            if (y&r).bit_count()==3:triple[v]+=mult[oid]
        local(full+[r],ys,nums,oid)
    for w,level,rank in [(dis,{16:440,17:467,18:516}[n] if actual else 440,0),(triple,36,3)]:
        if basic:continue
        known=sum((a&b).bit_count()==rank for a,b in combinations(full,2));add({i:-v for i,v in w.items()},-2*(level-known),None)
    N=len(reps)+len(pairs);eq=[]
    for r,b in sorted(cs.items()):
        rr=list(r)
        if b:rr.append((N,-b))
        eq.append((tuple(rr),0))
    for i in range(N):eq.append((((i,1),(N,-1)),0))
    return N+1,[0]*N+[1],eq,len(reps)
def main(n,act,read,degree=16,model=-1,basic=0):
    N,obj,eq,k=produce(n,act,degree,model,basic)
    print('built',n,act,N,len(eq),k,flush=True)
    path=HERE/(f'r16_{n}_{int(act)}.json' if model<0 else f'generic_{degree}_{model}_{n}_{int(act)}.json')
    if basic:path=path.with_stem(path.stem+'_basic')
    if read:cert=json.loads(path.read_text())['dual']
    else:cert=solve(N,obj,eq)
    if cert is None:print('search budget ended',flush=True);return
    val=verify(N,obj,eq,cert);info=dict(n=n,actual=act,variables=N,inequalities=len(eq),roots=k,upper=val,dual=cert)
    if read:assert info==json.loads(path.read_text())
    else:path.write_text(json.dumps(info,separators=(',',':'))+'\n')
    print(n,act,'upper',val,flush=True)
if __name__=='__main__':main(int(sys.argv[1]),bool(int(sys.argv[2])),sys.argv[3]=='check',*(map(int,sys.argv[4:])))
