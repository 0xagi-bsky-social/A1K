"""Incidence relaxation on the twelve sites of a single complete P10+P9 or P10+P10 star."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations,product
from functools import cache
import sys,subprocess,json
H=Path(__file__).resolve().parent;P=H.parent;sys.path[:0]=[str(P/'boards'),str(P/'stars'),str(P/'next')]
from orbit_prices import discover,exact
from star_autos import autos
from compact_projection import canonical_graph
from catalogue import physical

def bit(x):return sum(1<<v for v in x)
def im(t,g):return bit(g[i] for i in range(len(g)) if t>>i&1)
F=tuple(bit(map(int,z)) for z in '012 015 023 034 045 124 134 135 235 245'.split())
@cache
def input_data():return ''.join(' '.join(map(str,[d,*f]))+'\n' for d in range(1,18) for f in physical(d))
@cache
def projections(shape,binary,filter_code=0):
    rows=subprocess.run([str(binary),*([str(-filter_code)] if filter_code else []),*map(str,shape)],input=input_data(),text=True,capture_output=True,check=True).stdout.splitlines();m,n=map(int,rows[0].split());assert n==len(rows)-1
    out=[]
    for row in rows[1:]:
        k,*p=map(int,row.split());assert k==len(p);out.append(p)
    return out
@cache
def tokens():return {tuple(map(int,l.split())) for l in (P/'next/tokens.txt').read_text().splitlines()}
@cache
def rowtables(root,r,N,secondnine=False):
    ds=tuple(i for i in range(12) if r>>i&1);idx={bit(ds[k] for k in range(3) if m>>k&1):m for m in range(8)};known=[0]*16
    for t in root:known[8|idx[t&r]]+=1
    out=[];d=len(root)
    for A,B,C,T in product(range(4),range(4),range(4),range(2)):
        triples=(T+known[11]+known[13]+known[14]);over=A+B+C+T
        for s1,s2,s3 in product(range(9 if secondnine else 11),repeat=3):
            zero=N-d-over-s1-s2-s3
            if not 0<=zero<=20:continue
            ext=(zero,s1,s2,A,s3,B,C,T);v=ext+tuple(known[8:]);allowed=True
            for i in range(3):
                di=sum(v[j] for j in range(1,16) if j>>i&1)
                if di>(16 if secondnine=="unique" else 17):allowed=False;break
                form=tuple(sorted(4*v[15^(1<<j)]+v[(1<<j)|(1<<i)] for j in range(4) if i!=j))
                if (di,*form) not in tokens():allowed=False;break
            if not allowed:continue
            for m in (3,5,6,7):
                if sum(v[j] for j in range(1,16) if j&m==m)>(2 if m==7 else 6):allowed=False;break
            if allowed:out.append(ext)
    return out

@cache
def all_automorphisms(root):return autos(root)
def initial(d,N,binary,alpha=20,join=True,marked=None,interior=(),zero_sides=(),secondnine=False,nine_sites=(),support14=False,freeMixed=False):
    root=tuple(F)+tuple(t<<6 for t in (F if d==20 else F[1:]));assert len(root)==d
    known_out=set(marked or ())|set(interior);side_masks={63<<(6*j) for j in zero_sides}
    all_group=all_automorphisms(root);group=[g for g in all_group if (not known_out or {im(t,g) for t in known_out}==known_out) and (not side_masks or {im(t,g) for t in side_masks}==side_masks) and (not nine_sites or {g[a] for a in nine_sites}==set(nine_sites))];Y=[bit(z) for k in range(5) for z in combinations(range(12),k)];todo=set(Y);allmaps={}
    while todo:
        a=min(todo);orb={im(a,g) for g in group};todo-=orb
        for t in orb:allmaps[t]=a
    reps=sorted(set(allmaps.values()));repidx={t:i for i,t in enumerate(reps)};ix={t:repidx[z] for t,z in allmaps.items()};cap={t:(20,17,6,2,1)[t.bit_count()] for t in Y};red={};blocks=[];num=len(reps);ids={}
    def constraint(coefs,b):
        h=tuple(sorted((j,w) for j,w in coefs.items() if w));red[h]=min(red.get(h,b),b)
    def put(ts,b,s=1):
        w=Counter()
        for t in ts:w[ix[t]]+=s*cap[t]
        constraint(w,s*b)
    put(Y,N-d);put(Y,N-d,-1)
    for t in reps:
        if sum(not(r&t) for r in root)>=19:put([t],0)
    for side in (63,63<<6):
        put([t for t in Y if (t&side).bit_count()<=1],alpha)
    missed={t:bit(j for j,r in enumerate(root) if not t&r) for t in Y}
    for t in reps:
        if t:put([t],alpha-d+missed[t].bit_count())
    mixed=[t for t in Y if (t&63).bit_count()==2 and (t>>6).bit_count()==2]
    if d==20 and not freeMixed:put(mixed,2)
    if marked is not None:
        assert d==20 and all(t in mixed for t in marked)
        for t in mixed:
            put([t],int(t in marked))
    for side in side_masks:
        put([t for t in Y if t.bit_count()==4 and t&side==t],0)
    if known_out:
        for t in known_out:put([t],1,-1)
        fixed=[4096|r for r in root]+list(known_out)
        for t in reps:
            if t not in known_out and any((x&y)==(x&t)==(y&t) for x,y in combinations(fixed,2)):put([t],0)
        for w in known_out:
            for trace in [t for t in Y if (t&w)==t and t!=w]:
                k=trace.bit_count();put([t for t in Y if (t&w)==trace],(20,10,3,1)[k]-sum((r&w)==trace for r in root))
    valid=[t for t in Y if missed[t].bit_count()<19]
    for x in valid:
        if x.bit_count()!=4:continue
        for y in valid:
            if x==y:continue
            s=x&y
            if any((r&x)==s==(r&y) for r in root):
                k=cap[y];row=Counter({ix[x]:k});row[ix[y]]+=cap[y];constraint(row,k)
    # All rows with traces in a guaranteed-intersecting group meet one another.
    neighbors={}
    for i,x in enumerate(valid):
        neighbors[x]=bit(j for j,y in enumerate(valid) if x&y or missed[x]&missed[y])
    idx_y={t:i for i,t in enumerate(valid)}
    orders=[sorted(valid,key=lambda t,seed=seed:(-(neighbors[t].bit_count()) if seed%2==0 else 0,((t*2654435761)^(seed*747796405+t*(1+2*seed)))%2147483647)) for seed in range(6)]
    for x in [t for t in reps if t in idx_y]:
        for order in orders:
            eligible=neighbors[x];group_traces=[x];seen=missed[x]
            for y in order:
                if y!=x and eligible>>idx_y[y]&1:
                    group_traces.append(y);eligible&=neighbors[y];seen|=missed[y]
            put(group_traces,alpha-d+seen.bit_count())
    for t in reps:
        k=t.bit_count();occ=sum(r&t==t for r in root)
        if k in (1,2,3):put([u for u in Y if u&t==t],(17,6,2)[k-1]-occ)
        if 0<k<4 and occ:put([t],min((10,3,1)[k-1],cap[t]-occ))
    if support14:
        assert secondnine
        E=N-d;fresh=1<<13
        TY=[t for t in Y if t.bit_count()>=3]
        act={t:t if t.bit_count()==4 else t|fresh for t in TY}
        for t in reps:
            if t.bit_count()<3:put([t],0)
            if t.bit_count()==3:put([t],1)
        eboard=[t for t in TY if t.bit_count()==3]
        put(eboard,16)
        put(eboard,4*N-d-12*16-(0 if secondnine=="unique" else 2),-1)
        for t in (t for t in reps if t in act):
            R=act[t];miss=missed[t].bit_count()
            zs={R&act[w] for w in TY}-{R}
            for A in zs:
                k=A.bit_count();used=sum(R&r==A for r in root)
                b=(18 if k==0 and miss>=13 else (20,10,3,1)[k])-used
                if k==1:b=min(8,b)
                if b<0:put([t],0);continue
                coeff=Counter()
                for w in TY:
                    if act[w]&R==A:coeff[ix[w]]+=cap[w]
                coeff[ix[t]]+=(E-b)*cap[t];constraint(coeff,E)
            for w in TY:
                if w==t:continue
                X=act[w];z=R&X
                if any((r&R)==z==(r&X) for r in root):put([t,w],1)
        for h in range(13):
            site=(1<<h) if h<12 else fresh
            for k in (1,2):
                # The fresh-site degree is bounded above separately.
                if k==1:continue
                for a in range(12):
                    if site==(1<<a):continue
                    pair=site|(1<<a);used=sum((r&pair)==pair for r in root)
                    put([w for w in TY if act[w]&pair==pair],6-used)
        for i,j in combinations(range(12),2):
            u=fresh|1<<i|1<<j;put([w for w in TY if act[w]&u==u],2)
    # Orbit and allowable orientation of an incidence are independent of the fibre signature.
    cache_edge={}
    for r in root:
        for a in range(12):
            if not r>>a&1:continue
            u,v=[j for j in range(12) if r>>j&1 and j!=a];L=[(im(r,g),g[a],g[u]>g[v]) for g in group];ref=min((t,b) for t,b,fl in L);cache_edge[r,a]=ref,tuple({fl for t,b,fl in L if (t,b)==ref})
    def edge(r,a,sig):
        key,fl=cache_edge[r,a];return ('s',*key,min((sig[0],sig[2],sig[1],sig[3]) if v else sig for v in fl))
    def install(by,pats,multi):
        nonlocal num
        for label in sorted({k for opt in pats for k,w in opt if k[0]=='s'}):
            if label not in ids:ids[label]=num;num+=1
            by[label][ids[label]]=multi[label[1:3]]
        labels=sorted(set(by)|{k for opt in pats for k,w in opt});li={x:i for i,x in enumerate(labels)}
        blocks.append(([tuple(sorted(by[s].items())) for s in labels],sorted(tuple((li[s],w) for s,w in opt if w) for opt in pats)))
    def rep_orbits(xs,op):
        pending=set(xs);out=[]
        while pending:
            a=min(pending);u={op(a,g) for g in group};assert u<=pending;pending-=u;out.append((a,len(u)))
        return out
    for a,mult in rep_orbits(range(12),lambda x,g:g[x]):
        own=tuple(sorted(r^(1<<a) for r in root if r>>a&1));shape,labels=canonical_graph(own);assert len(labels)==5;known=bit(labels);stab=[g for g in group if g[a]==a];key={bit(w):min(im(bit(w),g) for g in stab) for k in range(4) for w in combinations(labels,k)}
        by=defaultdict(Counter);signs=Counter(cache_edge[r,a][0] for r in root if r>>a&1);pats=set()
        for y in Y:
            if y>>a&1:by['p',key[y&known]][ix[y]]+=cap[y]
        mode=0
        if secondnine:
            side=63 if a<6 else 4032
            mode=3 if a in nine_sites else 2 if (secondnine=="unique" or side in side_masks or any(side>>b&1 for b in nine_sites)) else 1
        source=projections(shape,binary,mode);relabs={i:bit(labels[j] for j in range(5) if i>>j&1) for i in range(32)}
        for pat in source:
            T=[relabs[k] for k in pat];v=Counter(('p',key[t]) for t in T)
            for r in (root if join else ()):
                if not r>>a&1:continue
                i,j=[z for z in range(12) if z!=a and r>>z&1];sig=[0]*4
                for t in T:sig[((t>>i)&1)+2*((t>>j)&1)]+=1
                v[edge(r,a,tuple(sig))]+=1
            pats.add(tuple(sorted(v.items())))
        install(by,pats,signs)
    for r,mult in rep_orbits(root,lambda x,g:im(x,g)):
        loc=[i for i in range(12) if r>>i&1];stab=[g for g in group if im(r,g)==r];trace=[bit(loc[i] for i in range(3) if h>>i&1) for h in range(8)];key={y:min(im(y,g) for g in stab) for y in trace};by=defaultdict(Counter);out=set();signs=Counter(cache_edge[r,a][0] for a in loc)
        for y in Y:by['p',key[y&r]][ix[y]]+=cap[y]
        for counts in rowtables(root,r,N,secondnine):
            qq=Counter()
            for u,w in zip(trace,counts):
                if w:qq['p',key[u]]+=w
            for i,a in (enumerate(loc) if join else ()):
                j,k=[b for b in range(3) if b!=i];sig=tuple(counts[(1<<i)|((t&1)<<j)|((t>>1)<<k)] for t in range(4));qq[edge(r,a,sig)]+=1
            out.add(tuple(sorted(qq.items())))
        install(by,out,signs)
    return (num,sorted(red.items()),blocks),dict(group=len(group),trace_orbits=len(reps),variables=num,blocks=[[len(k),len(t)] for k,t in blocks])

def run(d,N,bin,check):
    m,meta=initial(d,N,bin);fn=H/f'onehigh-{N}-{d}.json';old=json.loads(fn.read_text()) if check else None;print('N high built',N,d,meta,flush=True);cert=old['certificate'] if old else discover(m);score=exact(m,cert) if cert is not None else None;doc=dict(size=N,degree=d,meta=meta,margin=score,certificate=cert)
    if check:assert doc==old
    else:fn.write_text(json.dumps(doc,separators=(',',':'))+'\n')
    print('N high outcome',N,d,score,flush=True)
if __name__=='__main__':
    for d in map(int,sys.argv[4:]):run(d,int(sys.argv[3]),sys.argv[1],sys.argv[2]=='check')
