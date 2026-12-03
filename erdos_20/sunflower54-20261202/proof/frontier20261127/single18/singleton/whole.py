"""An actual row with one ordinary site x and three external sites; no exterior row can miss it."""
from pathlib import Path
from itertools import combinations,permutations
from functools import cache
from collections import Counter
import sys,subprocess
H=Path(__file__).resolve().parent;TOP=H.parent;sys.path.insert(0,str(TOP/'one_mark'))
from point_tables import bit,vertices,links,autos,expand,graph
sys.path.insert(0,str(TOP/'marked'))
from pricing import solve
def build(idx,mark,conflict=False,joint=False):
    import numpy as np
    from scipy.sparse import coo_matrix
    L,S=links(idx);F=L+tuple(t<<6 for t in S);n=max(F).bit_length();fresh=list(range(n,n+4-len(mark)));maxn=n+len(fresh);U=bit([*mark,*fresh]);ordinary=(1<<n)-1
    group=[tuple(g)+p for g in autos(F) if {g[x] for x in mark}==set(mark) for p in permutations(fresh)]
    root_rows=tuple((1<<maxn)|t for t in F);fixed=root_rows+(U,);miss=[r for r in F if not r&U]
    assert all(any(not bit(c)&r for r in miss) for c in combinations(range(n),4))
    def sf(u,v,w):return (u&v)==(v&w)==(u&w)
    T=[t for k in range(1,5) for tup in combinations(range(maxn),k) for t in [bit(tup)] if t&ordinary and t&U and t!=U and not any(sf(t,a,b) for a,b in combinations(fixed,2))]
    todo=set(T);reps=[];ix={};G=[tuple(1<<i for i in g) for g in group]
    def image(t,G):
        labs=[i for i in range(maxn) if t>>i&1]
        return {sum(g[i] for i in labs) for g in G}
    while todo:
        t=min(todo);orbit=image(t,G);assert orbit<=todo;todo-=orbit
        for v in orbit:ix[v]=len(reps)
        reps.append(t)
    counts=Counter(ix.values());pool={}
    def cut(items,b):
        k=tuple(sorted(Counter(ix[t] for t in items).items()))
        if k:pool[k]=min(pool.get(k,b),b)
    for z in reps:
        sz=z.bit_count();occ=sum(r&z==z for r in fixed);cap=1 if sz==4 else (14,6,2)[sz-1]-occ
        if sz<4:cut((t for t in T if t&z==z),cap)
        if sz<4:
            for r in fixed:
                if r&z==z:cap=min(cap,(7 if z&~ordinary else 8,3,1)[sz-1]);break
        cut([z],cap)
    for sz in (1,2,3):
        leftovers={bit(z) for z in combinations(range(maxn),sz)}
        while leftovers:
            sub=min(leftovers);leftovers-=image(sub,G);occ=sum(r&sub==sub for r in fixed)
            cut((t for t in T if t&sub==sub),(14,6,2)[sz-1]-occ)
    for r in fixed:
        for z in {t&r for t in T}:
            sz=z.bit_count();used=sum((s&r)==z for s in fixed if s!=r);cap=(20,10,3,1)[sz]-used
            if sz==1:cap=min(cap,(7 if z&~ordinary else 8)-int(r!=U and (r&U)==z))
            cut((t for t in T if t&r==z),cap)
    missed={t:sum(1<<j for j,r in enumerate(fixed) if not r&t) for t in T};where={t:i for i,t in enumerate(T)}
    adj={t:sum(1<<i for i,u in enumerate(T) if t&u or missed[t]&missed[u]) for t in T}
    @cache
    def clique(m):
        if not m:return 0
        b=m&-m;i=b.bit_length()-1;rest=m^b
        return max(clique(rest),1+clique(rest&sum(1<<j for j,s in enumerate(fixed) if s&fixed[i])))
    full=(1<<len(fixed))-1
    for t in reps:
        for order in [T,T[::-1],sorted(T,key=lambda s:-adj[s].bit_count())]:
            w=[t];left=adj[t];vs=missed[t]
            for s in order:
                if s!=t and left>>where[s]&1:w.append(s);left&=adj[s];vs|=missed[s]
            cut(w,20-clique(full^vs))
    if conflict:
        from math import lcm
        # A fully named row fixes its intersection with every other candidate.
        # Joint occurrence of any two mutually forbidden trace positions is impossible.
        N=len(T);caps={}
        for t in T:
            k=t.bit_count();u=1 if k==4 else (14,6,2)[k-1]-sum(r&t==t for r in fixed)
            for r in fixed:
                if r&t==t and k<4:u=min(u,(7 if t&~ordinary else 8,3,1)[k-1])
            caps[t]=u
        bad={}
        for i,t in enumerate(T):
            others=0
            for j,u in enumerate(T):
                if i==j or caps[t]<=0 or caps[u]<=0 or max(t.bit_count(),u.bit_count())<4:continue
                if any((t&u)==(r&t)==(r&u) for r in fixed):others|=1<<j
            bad[t]=others
        def cliqueprice(chosen):
            weights=[caps[t] for t in chosen];s=lcm(*weights);row=Counter()
            for t,w in zip(chosen,weights):row[ix[t]]+=s//w
            c=tuple(sorted(row.items()));pool[c]=min(s,pool.get(c,s))
        for t in reps:
            if not bad[t]:continue
            for j,u in enumerate(T):
                if bad[t]>>j&1:cliqueprice([t,u])
            for order in [T,T[::-1],sorted(T,key=lambda u:-bad[u].bit_count())]:
                chosen=[t];available=bad[t]
                for u in order:
                    if available>>where[u]&1:chosen.append(u);available&=bad[u]
                cliqueprice(chosen)
    B=[]
    def block(usage,patterns):
        assert patterns;keys=sorted(usage);ii=[];jj=[];vals=[];m={z:i for i,z in enumerate(keys)};items=sorted(patterns)
        for i,f in enumerate(items):
            for z,v in Counter(f).items():ii.append(i);jj.append(m[z]);vals.append(v)
        mat=coo_matrix((np.array(vals,dtype='int16'),(ii,jj)),shape=(len(items),len(keys))).tocsr()
        B.append(([usage[k] for k in keys],mat))
    for q in sorted({min(g[i] for g in group) for i in range(maxn)}):
        if q>=n:
            labels=[j for j in range(maxn) if U>>j&1 and j!=q]
            def code(t):return bit(i for i,z in enumerate(labels) if t>>z&1)
            usage={}
            for t in T:
                if t>>q&1:usage.setdefault(code(t),Counter())[ix[t]]+=1
            path=H/'external_signatures.txt'
            if not path.exists():
                cat=(TOP/'complete_through15.txt').read_text()
                with path.open('w') as out:subprocess.run(['/tmp/sf18_singleton'],input=cat,text=True,stdout=out,check=True)
            patterns=set()
            with path.open() as f:
                for line in f:
                    vals=list(map(int,line.split()));s=tuple(j for j,v in enumerate(vals) for _ in range(v))
                    if all(j in usage for j in s):patterns.add(s)
            block(usage,patterns);continue
        base=0 if q<6 else 6;e,V=graph(L if q<6 else S,q-base);V=[z+base for z in V];outside=U&~bit(V)&~(1<<q);stab=[g for g in group if g[q]==q];collapse={w:min(bit(V.index(g[h]) for i,h in enumerate(V) if w>>i&1) for g in stab) for w in range(1<<len(V))}
        def code(t):return collapse[bit(i for i,h in enumerate(V) if t>>h&1)]+64*(outside&t).bit_count()
        usage={}
        for t in T:
            if t>>q&1:usage.setdefault(code(t),Counter())[ix[t]]+=1
        selected=code(U) if q in mark else -1;domain=set(usage)
        trans={64*h+i:64*h+v for i,v in collapse.items() for h in range(4)}
        path=TOP/'one_mark'/('_'.join(map(str,e))+'.txt');patterns=set()
        with path.open() as f:
            for line in f:
                k,*raw=map(int,line.split());assert k==len(raw);a=[trans[w] for w in raw]
                if selected>=0:
                    if selected not in a:continue
                    a.remove(selected)
                if all(z in domain for z in a):patterns.add(tuple(sorted(a)))
        block(usage,patterns)
    if joint:
        from joint_mark import add_joint
        B.append(add_joint(F,n,mark,T,ix,U,group,graph,links,idx))
    return counts,pool,B
def run(idx,sites,check):
    for x in sites:
        conflict='--conflict' in sys.argv;c,a,b=build(idx,tuple(map(int,x.split(','))),conflict,'--joint' in sys.argv);print('one site',idx,x,len(c),len(a),[(len(k),p.shape[0]) for k,p in b],flush=True)
        u,d=solve(a,c,b,H/(f'outer_{idx}_{x}'+('_conflict' if conflict else '')+('_joint' if '--joint' in sys.argv else '')+'.json'),36,check)
        print('row exterior',idx,x,u,d,'need',36,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),[x for x in sys.argv[2:] if not x.startswith('--')],'--check' in sys.argv)
