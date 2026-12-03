"""A nineteen/twenty root, with a P9 marked in another site's link."""
from fullstars56 import *
from itertools import permutations
@cache
def potential(d,q):
    base=(0 if q<6 else 6);qq=q-base
    vertices=sorted(set(range(7))-{qq})
    ps=F[1:] if base and d==19 else F
    shared={(t^1<<qq)|64 for t in ps if t>>qq&1}
    all_designs={frozenset(im(t,g) for t in F) for g in permutations(vertices)}
    ok=[f for f in all_designs if shared<=f];assert len(ok)==1
    bins=sorted((t|1<<qq)<<base for t in ok[0] if not t&64)
    assert len(bins)==5
    if len(shared)==4:return [tuple(bins)]
    return [tuple(j for j in bins if j!=m) for m in bins]

@cache
def setups(d):
    all_cases=[]
    for q in ([0] if d==20 else [0,6,9]):
        root=tuple(F)+tuple(t<<6 for t in (F if d==20 else F[1:]));G=[g for g in all_automorphisms(root) if g[q]==q];todo=set(potential(d,q))
        while todo:
            k=min(todo);all_cases.append((q,k));todo-={tuple(sorted(im(t,g) for t in k)) for g in G}
    return all_cases
def run(d,N,binary,mode,j,ix):
    q,marks=setups(d)[ix];m,meta=initial(d,N,binary,join=j,interior=marks,secondnine=True,nine_sites=(q,));fn=H/f'reciprocal56-{N}-{d}-{ix}-join{int(j)}.json';old=json.loads(fn.read_text()) if mode=='check' else None;cert=old['cert'] if old else discover(m);margin=exact(m,cert) if cert is not None else None;doc=dict(degree=d,size=N,case=ix,q=q,marks=list(marks),meta=meta,cert=cert,margin=margin)
    if mode=='check':assert old==doc
    else:fn.write_text(json.dumps(doc,separators=(',',':'))+'\n')
    print('RECIPROCAL',N,d,ix,q,marks,j,margin,flush=True)
if __name__=='__main__':
    binary,mode,N,join,d=sys.argv[1:6];d=int(d)
    for ix in (map(int,sys.argv[6:]) if len(sys.argv)>6 else range(len(setups(d)))):run(d,int(N),binary,mode,bool(int(join)),ix)
