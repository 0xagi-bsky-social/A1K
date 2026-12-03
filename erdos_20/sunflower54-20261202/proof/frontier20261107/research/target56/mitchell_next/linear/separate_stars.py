"""Coordinate projected point-link polytopes via an exact weighted clique oracle."""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import chain
from pathlib import Path
import subprocess,sys,json
from eight import HERE,cores,decode,constraints
from extend import partition
from moments import site_generators,verify

def tables(case,n):
    g=cores()[case];h=decode(g)
    pool,groups=constraints(h,n)
    O=partition(g,h,n,pool);typ={x:i for i,rs in enumerate(O) for x in rs}
    info={}
    ps=list(site_generators(g,h,n));seen=set()
    for p in range(n):
        if p in seen:continue
        seen.add(p);z=[p]
        while z:
            a=z.pop()
            for perm in ps:
                b=perm[a]
                if b not in seen:seen.add(b);z.append(b)
        xs=[x for x in pool if x>>p&1];cs=Counter(typ[x] for x in xs);keys=sorted(cs)
        info[p]=(xs,keys,[cs[i] for i in keys])
    eq=set()
    for js,c in groups:
        row=tuple(sorted(Counter(typ[pool[j]] for j in js).items()));eq.add((row,c))
    return h,O,typ,info,sorted(eq)

class Oracle:
    def __init__(self,exe):
        self.proc=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    def optimum(self,case,n,h,p,xs,typ,wt):
        items=[(x,wt[typ[x]]) for x in xs if wt.get(typ[x],0)]
        line=[case,n,p,2,*h,len(items),*chain.from_iterable(items)]
        self.proc.stdin.write(' '.join(map(str,line))+'\n');self.proc.stdin.flush()
        val,k,*vals=map(int,self.proc.stdout.readline().split())
        assert len(vals)==k and set(vals)<=set(h)|set(xs)
        assert sum(wt.get(typ[x],0) for x in vals if x in typ)==val
        return val,vals
    def close(self):
        self.proc.stdin.close();assert self.proc.wait()==0

def rowcut(w,keys,counts):return tuple((i,z*c) for i,z,c in zip(keys,w,counts) if z)

def seek(case,n,exe,check):
    h,O,typ,info,eq=tables(case,n);cost=[len(rs) for rs in O];machine=Oracle(exe)
    file=HERE/f'star_cuts_{case}_{n}.json';tracks=[]
    def price(p,w):
        xs,keys,counts=info[p]
        val,views=machine.optimum(case,n,h,p,xs,typ,dict(zip(keys,w)))
        vec=Counter(typ[x] for x in views if x in typ)
        return val,[vec[i] for i in keys]
    if check:
        data=json.loads(file.read_text())
        for p,w,c in data['cuts']:
            assert all(type(x)==int and x>=0 for x in w)
            c2,vs=price(p,w);assert c2==c
            _,keys,counts=info[p];eq.append((rowcut(w,keys,counts),c))
        bound=8+verify(len(O),cost,eq,data['root'])
        assert bound==data['upper']
    else:
        import numpy as np
        from scipy.optimize import linprog
        from math import lcm
        def root():
            mat=np.zeros((len(eq),len(O)))
            for j,(ab,c) in enumerate(eq):
                for i,x in ab:mat[j,i]=x
            return linprog(-np.array(cost),A_ub=mat,b_ub=[c for a,c in eq],bounds=(0,1))
        history={p:[] for p in info}
        for rd in range(45):
            r=root();assert r.success;new=0
            if 8-r.fun<57-1e-6:break
            for p,(xs,keys,counts) in info.items():
                if not keys:continue
                cmp=r.x[keys]*np.asarray(counts);old=history[p]
                for it in range(100):
                    if old:
                        q=linprog(-cmp,A_ub=old,b_ub=[1]*len(old),bounds=(0,1));assert q.success
                        if -q.fun<=1+1e-7:break
                        a=[Fraction(float(y)).limit_denominator(1000) for y in q.x]
                        d=lcm(*(v.denominator for v in a))
                        if d<100000:w=[int(y*d) for y in a]
                        else:w=[round(10000*float(y)) for y in a]
                    else:w=[1]*len(keys)
                    b,vs=price(p,w)
                    if vs not in old:old.append(vs)
                    if np.dot(w,cmp)>b+1e-6:
                        eq.append((rowcut(w,keys,counts),b));tracks.append((p,w,b));new+=1;break
                    if vs in old[:-1]:break
            if not new:break
        r=root();scale=10**7
        dual=[scale,[(j,round(-q*scale)) for j,q in enumerate(r.ineqlin.marginals) if round(-q*scale)>0]]
        bound=8+verify(len(O),cost,eq,dual)
        file.write_text(json.dumps(dict(cuts=tracks,root=dual,upper=bound),separators=(',',':'))+'\n')
    machine.close()
    print(case,n,'upper',bound,'cuts',len(tracks) if not check else len(data['cuts']),flush=True)
if __name__=='__main__':
    for a in sys.argv[3:]:
        q,n=map(int,a.split('/'));seek(q,n,sys.argv[2],sys.argv[1]=='check')
