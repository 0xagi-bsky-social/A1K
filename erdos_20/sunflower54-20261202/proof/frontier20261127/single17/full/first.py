"""One-row and complete ordinary-star pricing with marked internal four-sets at a seventeen-point."""
from pathlib import Path
from itertools import combinations,product,permutations
from collections import Counter
from functools import cache
import sys,subprocess,json
H=Path(__file__).resolve().parent;TOP=H.parents[1]/'single18';sys.path[:0]=[str(TOP/'one_mark'),str(TOP/'marked')]
from point_tables import bit,vertices,autos,expand,graph,positions
from pricing import solve
from hall_rows import cuts as hall
def parts(a):
    F=tuple(map(int,(H.parent/f'first_{a}.txt').read_text().split()));return tuple(t for t in F if t<64),tuple(t>>6 for t in F if t>=64)
def opts(a,mode):
    L,S=parts(a);listx=positions(L);listy=positions(S)
    if mode=='both':return [(i,j) for i in listx for j in listy]
    if mode=='xonly':return [(i,None) for i in listx]
    if mode=='yonly':return [(None,j) for j in listy]
    assert mode in ('empty','xempty','yempty','free');return [(None,None)]
def table(edges,N=None):
    key='_'.join(map(str,edges));pure='_global8' if '--global8' in sys.argv else '_pure8' if '--pure8' in sys.argv else '_h60' if '--local60' in sys.argv else '';path=H/('ordinary_'+pure+(f'geo{N}_' if N else '')+key+'.txt')
    if not path.exists():
        from tempfile import NamedTemporaryFile
        with (TOP/'complete_through15.txt').open() as i,NamedTemporaryFile(dir=H,delete=False) as o:
            subprocess.run([f'/tmp/sf17_local_ordinary_{N}{pure}' if N else '/tmp/sf18_general_ordinary',*map(str,edges)],stdin=i,stdout=o,check=True);name=o.name
        Path(name).replace(path)
    with path.open() as f:
        _,n=map(int,next(f).split());data=[tuple(map(int,l.split()[1:])) for l in f]
    assert len(data)==n;return data
def marked_table(edges,N=None):
    from tempfile import NamedTemporaryFile
    key='_'.join(map(str,edges))
    pure='_global8' if '--global8' in sys.argv else '_pure8' if '--pure8' in sys.argv else '_h60' if '--local60' in sys.argv else ''
    prior=TOP/'one_mark'/(key+'.txt')
    path=prior if prior.exists() and not N else H/('marked_'+pure+(f'geo{N}_' if N else '')+key+'.txt')
    if not path.exists():
        with (TOP/'complete_through15.txt').open() as i,NamedTemporaryFile(dir=H,delete=False) as o:
            subprocess.run([f'/tmp/sf17_local_marked_{N}{pure}' if N else '/tmp/sf18_single_mark_all','0','free',*map(str,edges)],stdin=i,stdout=o,check=True);name=o.name
        Path(name).replace(path)
    with path.open() as f:
        for line in f:
            count,*row=map(int,line.split());assert count==len(row);yield row
def build(a,mode,js,N,domain=False,multi=None,fresh=0,empty_sides=()):
    import numpy as np
    from scipy.sparse import coo_matrix
    L,S=parts(a);F=L+tuple(r<<6 for r in S);n=max(F).bit_length();P=1<<n;Y=(P-1)^63;lx,ly=opts(a,mode)[js]
    ma=tuple(x for x in (lx,None if ly is None else ly<<6) if x is not None);zero=tuple(z for z,m in [(63,lx),(Y,ly)] if m is None and not(mode=='xempty' and z==Y) and not(mode=='yempty' and z==63));known=tuple(t|P for t in F)+ma;G=[g for g in autos(F) if all(expand(t,g)==t for t in ma)]
    if mode=="free":zero=()
    original_n=n
    if multi is not None:
        n+=fresh;P=1<<n;ma=tuple(multi);zero=tuple(empty_sides);known=tuple(t|P for t in F)+ma
        extra=list(range(original_n,n));G=[]
        for g in autos(F):
            for e in permutations(extra):
                perm=tuple(g)+e
                if {expand(t,perm) for t in ma}==set(ma):G.append(perm)
        assert mode=="empty" and not "--opposite" in sys.argv
    pinned=globals().get('pinned')
    if pinned:
        q0,common_mask,required,degree_ranges=pinned
        fixed=[i for i in range(n) if common_mask>>i&1]+[q0]
        G=[g for g in G if all(g[i]==i for i in fixed)]
    secondary=13 if '--max13' in sys.argv else 14
    nine="--nine" in sys.argv;opposite="--opposite" in sys.argv
    geo=N if '--local' in sys.argv else None
    maxmatching=7 if '--pure8' in sys.argv or '--global8' in sys.argv else 8
    if '--pure8' in sys.argv or '--global8' in sys.argv:assert a==7 and geo and nine
    if geo:assert a in range(11)
    if nine or opposite:assert a in range(11) and "--tight" in sys.argv
    def sf(t,r,s):return (t&r)==(t&s)==(s&r)
    T=[bit(v) for k in range(1,5) for v in combinations(range(n),k) if bit(v) not in ma and not any(k==4 and bit(v)&z==bit(v) for z in zero) and not any(sf(bit(v),r,s) for r,s in combinations(known,2))]
    fixed_board=16 if '--size16' in sys.argv else 17 if '--size17' in sys.argv else 18 if '--size18' in sys.argv else 0
    if fixed_board:
        assert '--tight' in sys.argv and N in (55,56) and mode=='free'
        from math import comb
        Bsize=fixed_board-n-1
        T=[t for t in T if 4-t.bit_count()<=Bsize]
    if pinned:
        T=[t for t in T if not(t>>q0&1) or (t&common_mask) in required]
    if '--six' in sys.argv:
        assert a==0 and N==55
        neighbors=0
        for f in F:
            if f>>12&1:neighbors|=f^(1<<12)
        T=[t for t in T if not(t>>12&1 and t&neighbors)]
    if fresh:
        assert '--basic' in sys.argv
        T=[t for t in T if t&((1<<original_n)-1)]
    if '--last-y' in sys.argv:
        assert a==7 and mode=='yonly' and js==8
        permitted={expand(ly<<6,g) for g in autos(F)}
        T=[t for t in T if t.bit_count()!=4 or t&63 or t in permitted]
    todo=set(T);reps=[];ix={}
    while todo:
        t=min(todo);o={expand(t,g) for g in G};assert o<=todo;todo-=o
        for u in o:ix[u]=len(reps)
        reps.append(t)
    A={};C=Counter(ix.values());smalls=tuple(range(n)) if '--tight' in sys.argv else (7,8,10,11) if a==7 else ()
    def put(row,b):
        k=tuple(sorted((j,v) for j,v in row.items() if v));A[k]=min(A.get(k,b),b)
    def cut(seq,b):
        row=Counter(ix[t] for t in seq)
        if row:put(row,b)
    for k in (1,2,3):
        temp={bit(v) for v in combinations(range(n),k)}
        while temp:
            t=min(temp);temp-={expand(t,g) for g in G};u=secondary if k==1 and t.bit_length()-1 in smalls else 15
            cap=(u,6,2)[k-1]-sum(s&t==t for s in known)
            cut((r for r in T if r&t==t),cap)
    if fixed_board:
        from math import comb
        for t in reps:cut([t],comb(Bsize,4-t.bit_count()))
        vol=Counter()
        for t in T:vol[ix[t]]+=4-t.bit_count()
        mn=8 if N==55 else 10
        put(vol,14*Bsize)
        put({j:-w for j,w in vol.items()},-max(mn*Bsize,4*N-17-14*n))
    if pinned:
        for tr,num in required.items():
            row=Counter(ix[t] for t in T if t>>q0&1 and t&common_mask==tr)
            put(row,num);put({j:-w for j,w in row.items()},-num)
        for v,(lo,hi) in degree_ranges.items():
            used=sum(bool(t>>v&1) for t in known)
            row=Counter(ix[t] for t in T if t>>v&1)
            put(row,hi-used);put({j:-w for j,w in row.items()},used-lo)
    if '--order56nine' in sys.argv:
        assert a==9 and N==56 and n==12 and pinned and degree_ranges[q0]==(9,9)
        for side in (tuple(range(6)),tuple(range(6,12))):
            assert all(any((f>>v&1) and (f>>w&1) for f in F) for v,w in combinations(side,2))
            for k in range(1,7):
                for subset in combinations(side,k):
                    m=bit(subset)
                    required_sum=10*k-int(q0 not in side or q0 in subset)
                    used=sum((r&m).bit_count() for r in known)
                    row=Counter()
                    for t in T:row[ix[t]]-=(t&m).bit_count()
                    put(row,used-required_sum)
    if '--six' in sys.argv:
        assert a==0 and N==55 and geo and nine and secondary==14
        v=12
        neighborhood={j for f in F if f>>v&1 for j in range(n) if j!=v and f>>j&1}
        assert len(neighborhood)==6 and all(g[v]==v for g in G)
        for q,d in [(v,6)]+[(s,14) for s in sorted(neighborhood)]:
            capq=d-sum(bool(f>>q&1) for f in known)
            coeff=Counter(ix[t] for t in T if t>>q&1)
            put(coeff,capq);put({j:-w for j,w in coeff.items()},-capq)
    for t in reps:
        k=t.bit_count();cap=1 if k==4 else (15,6,2)[k-1]-sum(s&t==t for s in known)
        if k<4 and any(s&t==t for s in known):cap=min(cap,(10,3,1)[k-1])
        if nine and k==1:cap=min(cap,maxmatching)
        cut([t],cap)
    for f in known:
        for u in {f&t for t in T}:
            k=u.bit_count();used=sum((f&s)==u for s in known if s!=f);cap=(20,10,3,1)[k]-used
            if k==0 and sum(not(f&s) for s in F)>=12:cap=min(cap,18-used)
            if nine and k==1:
                if '--ten-eight' in sys.argv and f&P and sum(s!=f and (s&f)==P for s in known)>=10:cap=min(cap,7-used)
                if '--entire' in sys.argv:cap=min(cap,maxmatching-used)
                else:cap=min(cap,maxmatching-sum(s!=f and s&f==u for s in ma))
            cut((t for t in T if t&f==u),cap)
    if '--pair8' in sys.argv:
        for f in known:
            sites=[v for v in vertices((f,)) if (1<<v)!=P]
            for u,v in combinations(sites,2):
                bu=1<<u;bv=1<<v
                used=sum((f&t) in (bu,bv) for t in known if t!=f)
                cut([t for t in T if f&t in (bu,bv)],15-used)
            if f&P and sum(s!=f and s&f==P for s in known)>=8:
                for u in sites:
                    bu=1<<u;used=sum(f&s==bu for s in known if s!=f)
                    cut([t for t in T if f&t==bu],7-used)
    if '--c62' in sys.argv:
        for f in known:
            for x in vertices((f,)):
                def weight(t):
                    h=t&f
                    return 2 if not h else int(h.bit_count()==1 and not(h>>x&1))
                row=Counter()
                for t in T:row[ix[t]]+=weight(t)
                put(row,(60 if '--c60' in sys.argv else 61 if '--c61' in sys.argv else 62)-sum(weight(s) for s in known if s!=f))
    miss={t:sum(1<<i for i,f in enumerate(known) if not(t&f)) for t in T}
    idx={t:i for i,t in enumerate(T)};adj={t:sum(1<<i for i,u in enumerate(T) if (u&t) or (miss[t]&miss[u])) for t in T}
    @cache
    def clique(m):
        if not m:return 0
        u=m&-m;i=u.bit_length()-1;z=m^u
        return max(clique(z),1+clique(z&sum(1<<j for j,r in enumerate(known) if r&known[i])))
    full=(1<<len(known))-1
    for t in reps:
        for order in (T,T[::-1],sorted(T,key=lambda s:-adj[s].bit_count())):
            cand=adj[t];m=miss[t];chosen=[t]
            for u in order:
                if u!=t and (cand>>idx[u])&1:chosen.append(u);cand&=adj[u];m|=miss[u]
            cut(chosen,20-clique(full^m))
    if '--hall' in sys.argv:
        # Count all exterior traces, including the distinguished internal members.
        from clone_hall_cuts import blocker_mask
        withmarks=T+list(ma);where={v:i for i,v in enumerate(withmarks)}
        # Use one separate auxiliary coordinate per named trace, then merge back into global multiplicities.
        def hallcut(row,b):
            result=Counter()
            for i,v in row.items():
                t=withmarks[i]
                if t in ma:b-=v
                else:result[ix[t]]+=v
            put(result,b)
        hall(N,F,withmarks,G,expand,{t:1 for t in withmarks},where,hallcut)
    B=[]
    if '--linearlow' in sys.argv:
        assert pinned and '--basic' not in sys.argv
        return C,A,B,N-len(known)
    if '--basic' in sys.argv:
        assert multi is not None and not domain
        return C,A,B,N-len(known)
    for q in sorted({min(g[i] for g in G) for i in range(n)}):
        bs=0 if q<6 else 6;edges,V=graph(S if bs else L,q-bs);V=[v+bs for v in V];st=[g for g in G if g[q]==q]
        cb={s:min(bit(V.index(g[v]) for i,v in enumerate(V) if s>>i&1) for g in st) for s in range(1<<len(V))}
        other=lx if bs else (None if ly is None else ly<<6)
        far=other if opposite and other is not None else 0
        def code(t):return cb[bit(i for i,v in enumerate(V) if t>>v&1)]+64*(t&far).bit_count()
        usage={}
        for t in T:
            if t>>q&1:usage.setdefault(code(t),Counter())[ix[t]]+=1
        anchor=[code(m) for m in ma if m>>q&1];ps=set()
        for tpl in (marked_table(edges,geo) if opposite else table(edges,geo)):
            if q in smalls and len(tpl)+len(edges)>secondary:continue
            if pinned and q in degree_ranges and not degree_ranges[q][0]<=len(tpl)+len(edges)<=degree_ranges[q][1]:continue
            if '--local60' in sys.argv:
                minimum=(10 if secondary==13 else 8) if N==56 else (8 if secondary==13 else 7)
                if len(tpl)+len(edges)<minimum:continue
            if '--order56nine' in sys.argv and len(tpl)+len(edges)<(10 if q!=q0 and (q<6)==(q0<6) else 9):continue
            if '--six' in sys.argv:
                if q==12 and len(tpl)+len(edges)!=6:continue
                if q!=12 and neighbors>>q&1 and len(tpl)+len(edges)!=14:continue
            a0=[cb[w%64]+(64*(w//64) if far else 0) for w in tpl]
            for v in anchor:
                if v not in a0:break
                a0.remove(v)
            else:
                if all(v in usage for v in a0):ps.add(tuple(sorted(a0)))
        assert ps;keys=sorted(usage);m={v:i for i,v in enumerate(keys)};ii=[];jj=[];vv=[]
        for i,row in enumerate(sorted(ps)):
            for z,v in Counter(row).items():ii.append(i);jj.append(m[z]);vv.append(v)
        mat=coo_matrix((np.array(vv,dtype='int16'),(ii,jj)),shape=(len(ps),len(keys))).tocsr()
        B.append(([usage[z] for z in keys],mat))
    if '--color' in sys.argv:
        from colored import add as colored_blocks
        colored_blocks(N,F,ma,T,ix,G,B,a)
    if domain:return C,A,B,N-len(known),(F,ma,T,ix,G)
    return C,A,B,N-len(known)
def run(a,mode,N,jobs):
    for j in jobs:
        C,A,B,target=build(a,mode,j,N);p=H/(f'first_{a}_{mode}_{j}_{N}'+('_hall' if '--hall' in sys.argv else '')+('_tight' if '--tight' in sys.argv else '')+('_nine' if '--nine' in sys.argv else '')+('_opposite' if '--opposite' in sys.argv else '')+('_c62' if '--c62' in sys.argv else '')+('_h60' if '--c60' in sys.argv else '_h61' if '--c61' in sys.argv else '')+('_six' if '--six' in sys.argv else '')+('_pair8' if '--pair8' in sys.argv else '')+next((t.replace('--','_') for t in sys.argv if t in ('--size16','--size17','--size18')),'')+('_loc60' if '--local60' in sys.argv else '')+('_max13' if '--max13' in sys.argv else '')+('_local' if '--local' in sys.argv else '') +('_color' if '--color' in sys.argv else '')+('_entire' if '--entire' in sys.argv else '')+('_exact18' if '--exact18' in sys.argv else '')+('_palette' if '--palette' in sys.argv else '')+('_ten8' if '--ten-eight' in sys.argv else '')+('_last_y' if '--last-y' in sys.argv else '')+('_global8' if '--global8' in sys.argv else '_pure8' if '--pure8' in sys.argv else '')+'.json')
        print('first',a,mode,j,N,[(len(v),P.shape[0]) for v,P in B],flush=True)
        u,d=solve(A,C,B,p,target,'--check' in sys.argv,[] if '--check' not in sys.argv else None)
        print('external size',a,mode,j,u,d,'needed',target,flush=True)
if __name__=='__main__':
    a=int(sys.argv[1]);mode=sys.argv[2];N=int(sys.argv[3]);jobs=[int(x) for x in sys.argv[4:] if not x.startswith('--')];run(a,mode,N,jobs or list(range(len(opts(a,mode)))))
