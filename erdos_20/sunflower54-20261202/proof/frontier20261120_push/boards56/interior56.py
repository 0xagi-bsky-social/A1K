"""One or two actual side-internal rows at a P10/P9 or P10/P10 point."""
from fullstars56 import *

def representative_internals(d,k):
    side=tuple(F if (d==20 or k==0) else F[1:]);group=autos(side);todo={bit(z) for z in combinations(range(6),4)};out=[]
    while todo:
        x=min(todo);orb={im(x,g) for g in group};assert orb<=todo;todo-=orb;out.append(x<<(6*k))
    return out

def setups(d):
    a=representative_internals(d,0);b=representative_internals(d,1);assert a==[15]
    return [((),(0,1)),*(( (x,), (1,)) for x in a),*(( (y,), (0,)) for y in b if d!=20),*(( (x,y), ()) for x in a for y in b)]

def run(d,N,bin,mode,joined,exhaustMixed=None):
    for ix,(marked,zero) in enumerate(setups(d)):
        path=H/f'interior56-{N}-{d}-{ix}-join{int(joined)}.json';m,meta=initial(d,N,bin,join=joined,interior=marked,zero_sides=zero,marked=exhaustMixed);old=json.loads(path.read_text()) if mode=='check' else None;cert=old['cert'] if old else discover(m);score=exact(m,cert) if cert is not None else None;doc=dict(degree=d,rows=N,case=ix,marks=list(marked),zero=list(zero),meta=meta,cert=cert,margin=score)
        if mode=='check':assert old==doc
        else:path.write_text(json.dumps(doc,separators=(',',':'))+'\n')
        print('INTERNALS',N,d,ix,marked,zero,joined,score,flush=True)
if __name__=='__main__':
    for d in map(int,sys.argv[5:]):run(d,int(sys.argv[3]),sys.argv[1],sys.argv[2],bool(int(sys.argv[4])))
