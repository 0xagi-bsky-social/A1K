"""Check all one-row extensions up to the automorphisms of a linear core."""
from collections import Counter
from itertools import permutations,combinations
from functools import cache
from eight import HERE,cores,decode,inds,constraints,price,seek
import json,sys

@cache
def automorphisms(g):
    groups={}
    for i,r in enumerate(g):groups.setdefault(r.bit_count(),[]).append(i)
    from itertools import product
    result=[]
    for z in product(*(permutations(s) for s in groups.values())):
        p={i:j for ss,tt in zip(groups.values(),z) for i,j in zip(ss,tt)}
        if all(sum(1<<p[k] for k in inds(r))==g[p[i]] for i,r in enumerate(g)):
            result.append(tuple(p[i] for i in range(8)))
    return result

def partition(g,h,n,pool):
    inc=[sum(1<<i for i,r in enumerate(h) if r>>k&1) for k in range(n)]
    @cache
    def canonical(a):
        return min(tuple(sorted(sum(1<<p[j] for j in inds(m)) for m in a)) for p in automorphisms(g))
    groups={}
    for x in pool:
        sig=canonical(tuple(sorted(inc[k] for k in inds(x))))
        groups.setdefault(sig,[]).append(x)
    return [sorted(b) for sig,b in sorted(groups.items())]

def system(rows,n,forbid=()):
    p,old=constraints(rows,n)
    bad=set(forbid);gs=old+[( [i for i,x in enumerate(p) if x in bad],0)] if bad else old
    return p,gs

def trial(h,n,bad,cert=None):
    p,gs=system(h,n,bad)
    ys,d=seek(len(p),gs) if cert is None else cert
    assert d>0 and all(type(j)==int and type(w)==int and w>0 and 0<=j<len(gs) for j,w in ys)
    return len(h)+price(len(p),gs,ys,d)//d,[ys,d]

def run(case,n,check):
    g=cores()[case];h=decode(g)
    p,_=constraints(h,n);orbits=partition(g,h,n,p)
    file=HERE/f'extended_{case}_{n}.json'
    data=json.loads(file.read_text()) if check else None
    bad=set();rec=[];count=0
    def root(c=None):return trial(h,n,bad,c)
    while True:
        u,cert=root(data['root'] if check and count==len(data['steps']) else None) if not check or count==len(data['steps']) else (57,None)
        if u<57 or (check and count==len(data['steps'])):break
        old=len(bad)
        js=[data['steps'][count][0]] if check else [j for j in range(len(orbits)) if orbits[j][0] not in bad]
        for j in js:
            xs=orbits[j];assert xs[0] not in bad
            b,test=trial(h+[xs[0]],n,bad,data['steps'][count][1] if check else None)
            if b<57:
                rec.append([j,test]);bad.update(xs);count+=1
            elif check:raise ValueError('invalid orbit exclusion')
        if len(bad)==old:
            u,cert=root();break
    if check:assert u==data['bound'] and len(data['steps'])==count
    else:file.write_text(json.dumps(dict(steps=rec,root=cert,bound=u),separators=(',',':'))+'\n')
    print(case,n,len(p),len(orbits),len(bad),count,u,flush=True)
if __name__=='__main__':
    for a in sys.argv[2:]:
        case,n=map(int,a.split('/'));run(case,n,sys.argv[1]=='check')
