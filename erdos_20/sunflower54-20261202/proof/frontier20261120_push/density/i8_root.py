"""Two-row necessary system for a complete disjoint triple class of eight at a large site."""
from collections import Counter,defaultdict
from itertools import combinations,permutations
from functools import cache
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'stars'))
from star_autos import autos
sys.path.insert(0,str(ROOT.parent/'dense'))
from price_sparse import solve
sys.path.insert(0,str(ROOT.parents[1]/'frontier20261107/research/target56/mitchell_next/linear'))
from moments import verify
from star_patterns import models

def bits(seq):return sum(1<<i for i in seq)
def sf(a,b,c):return (a&b)==(a&c)==(b&c)
def build(index,n=18,level=0):
    A=models[8][index];na=max(A).bit_length()
    ar=tuple(range(na,na+3));origin=bits(ar);p=1<<(na+3)
    named=(p<<1)-1;tail=((1<<n)-1)^named
    fixed=[p|r for r in A]+[p|origin]
    anchor=fixed[-1];qA=(1<<na)-1
    forbidden=bits(i for i in range(na) if sum(a>>i&1 for a in A)>1)
    # Any other central triple must meet the witness, may reuse only leaves
    # of the classified eight, and belongs to the other intersecting side.
    pool=[]
    for c in combinations(range(n),4):
        r=bits(c)
        if r in fixed:continue
        if r&p and (not r&origin or r&forbidden or any(sf(r,a,b) for a,b in combinations(fixed,2))):continue
        pool.append(r)
    # Under the action on anonymous sites, a 4-set orbit is determined by
    # its named trace. For two ordered sets the anonymous overlap also matters.
    names=[r&named for r in pool]
    perms=[]
    for u in autos(A):
        for a in permutations(ar):
            im=[*u,*a,na+3]
            perms.append({z:bits(im[i] for i in range(na+4) if z>>i&1) for z in set(names)})
    orb={};reps={};pair_ids={};pair_orbit={}
    for j,z in enumerate(names):
        if z in orb:continue
        k=len(reps);reps[k]=j
        for pi in perms:orb[pi[z]]=k
    mult=Counter(orb[z] for z in names);rows={}
    def pair(a,b,over):
        u,v=sorted((a,b));key=(u,v)
        if key not in pair_orbit:
            nm=len(pair_orbit)+1
            for pi in perms:pair_orbit[tuple(sorted((pi[u],pi[v])))]=nm
        return pair_ids.setdefault((pair_orbit[key],over),len(reps)+len(pair_ids))
    def add(count,b,cond):
        z=Counter(count)
        if cond is not None:z[cond]-=b;b=0
        k=tuple(sorted((i,v) for i,v in z.items() if v))
        if k or b<0:rows[k]=min(rows.get(k,b),b)
    def total(w,lo,hi,cond):
        add(w,hi,cond)
        add({i:-v for i,v in w.items()},-lo,cond)
    def local(f,pos,vs,cond):
        cnt=Counter(vs);total(cnt,57-len(f),57-len(f),cond)
        sub=defaultdict(Counter);fib=[defaultdict(Counter) for r in f]
        for r,v in zip(pos,vs):
            z=(r-1)&r
            while z:sub[z][v]+=1;z=(z-1)&r
            for i,a in enumerate(f):fib[i][r&a][v]+=1
        for a,w in sub.items():
            num=sum(r&a==a for r in f);k=a.bit_count()
            lim=(0,16,6,2)[k];lb=15 if a==p else (6 if k==1 else 0)
            total(w,lb-num,lim-num,cond) if k==1 else add(w,lim-num,cond)
        if level:
            for a in range(n):
                u=1<<a
                if u==p:continue
                w=sub[u]+sub[p]
                known=sum(bool(z&u)+bool(z&p) for z in f)
                add(w,31-known,cond)
        for i,a in enumerate(f):
            fx=Counter(b&a for b in f if b!=a)
            for t in set(fib[i])|set(fx)|{0}:
                v=fib[i][t];k=t.bit_count()
                add(v,(20,8,3,1)[k]-fx[t],cond)
                if k==0:add({j:-c for j,c in v.items()},fx[t]-13,cond)
            w=Counter()
            for t,v in fib[i].items():
                if t.bit_count()>=2:w.update(v)
            add(w,(15 if level else 18)-sum((r&a).bit_count()>=2 for r in f),cond)
        if cond is not None:
            for i in cnt:add({i:1,cond:-1},0,None)
    local(fixed,pool,[orb[z] for z in names],None)
    E,T=Counter(),Counter()
    for r,z in zip(pool,names):
        E[orb[z]]+=2*sum(not r&a for a in fixed)
        T[orb[z]]+=2*sum((r&a).bit_count()==3 for a in fixed)
    conditional={}
    for oid,j in reps.items():
        r=pool[j];z=names[j];adm=[];vs=[]
        for y,key in zip(pool,names):
            if y==r or any((a&(y|r))==(r&y) for a in fixed):continue
            if y&p and r&p and (y&r)==p:continue
            i=pair(z,key,(r&y&tail).bit_count());adm.append(y);vs.append(i)
            if not r&y:E[i]+=mult[oid]
            if (r&y).bit_count()==3:T[i]+=mult[oid]
        local(fixed+[r],adm,vs,oid)
        conditional[oid]=Counter(v for y,v in zip(adm,vs) if y&p)
    N=len(reps)+len(pair_ids)
    for k,vec,lower in [(0,E,516),(3,T,36)]:
        known=sum((a&b).bit_count()==k for a,b in combinations(fixed,2))
        add({i:-v for i,v in vec.items()},-2*(lower-known),None)
    if level:
        from i8_completions import completions
        rest,_=completions(index,n)
        def hull(vectors,mults,condition):
            nonlocal N
            vectors=sorted(set(vectors))
            if not vectors:
                assert condition is not None
                add({condition:1},0,None)
                return
            assert all(all(i in mults for i,c in t) for t in vectors)
            base=N; N+=len(vectors)
            total({base+j:1 for j in range(len(vectors))},1,1,condition)
            prices=defaultdict(dict)
            for j,t in enumerate(vectors):
                for i,c in t:prices[i][base+j]=-c
            for i,c in mults.items():
                expr={i:c,**prices[i]}
                total(expr,0,0,None)
        def signature(vec):return tuple(sorted(vec.items()))
        center=[j for j,r in enumerate(pool) if r&p]
        cm=Counter(orb[names[j]] for j in center)
        seeds=[]
        for cs in rest:
            one=Counter(orb[c&named] for c in cs)
            seeds.append(signature(one))
        hull(seeds,cm,None)
        if level>=2:
            grouped=defaultdict(set)
            for cs in rest:
                for r,z in zip(pool,names):
                    if r&p and r not in cs:continue
                    vector=Counter(pair(z,y&named,(r&y&tail).bit_count()) for y in cs if y!=r)
                    grouped[orb[z]].add(signature(vector))
            assert len(reps)+len(pair_ids)<=N
            for oid in reps:hull(grouped[oid],conditional[oid],oid)
    eq=[]
    for k,b in sorted(rows.items()):
        v=list(k)
        if b:v.append((N,-b))
        eq.append((tuple(v),0))
    eq += [(((i,1),(N,-1)),0) for i in range(N)]
    return N+1,[0]*N+[1],eq,len(reps)
def run(index,mode,level=0):
    N,obj,eq,k=build(index,level=level)
    print('model',index,'variables',N,'inequalities',len(eq),'one-row orbits',k,flush=True)
    if mode=='size':return
    p=ROOT/(f'i8_root_{index}_full{level}.json' if level else f'i8_root_{index}.json')
    if mode=='check':
        if not p.exists():raise ValueError('missing certificate')
        cert=json.loads(p.read_text())['dual']
    else:cert=solve(N,obj,eq)
    if cert is None:
        print('discovery did not close model',flush=True);return
    v=verify(N,obj,eq,cert)
    info=dict(index=index,variables=N,inequalities=len(eq),orbits=k,upper=v,dual=cert)
    if mode=='check':assert info==json.loads(p.read_text())
    else:p.write_text(json.dumps(info,separators=(',',':')))
    print('upper',v,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else 0)
