"""Any two mixed rows at a complete twenty-star, independent of their sector maximality."""
from fullstars56 import *
@cache
def mark_pairs():
    root=tuple(F)+tuple(r<<6 for r in F);G=all_automorphisms(root);mixed=[a|(b<<6) for a in (bit(z) for z in combinations(range(6),2)) for b in (bit(z) for z in combinations(range(6),2))]
    left=min(mixed);G0=[g for g in G if im(left,g)==left];eligible={r for r in mixed if r!=left and all((left&r)!=(left&s) or (left&r)!=(r&s) for s in root)};records={}
    while eligible:
        y=min(eligible);o={im(y,g) for g in G0};assert o<=eligible;eligible-=o
        marks=(left,y);symm=[g for g in G if {im(s,g) for s in marks}==set(marks)]
        for side in ([0] if any(g[0]>=6 for g in symm) else [0,1]):
            v=(left,y,side);records[v]=True
    return sorted(records)
def run(N,i,bin,mode):
    x,y,z=mark_pairs()[i];m,meta=initial(20,N,bin,join=False,interior=(x,y),zero_sides=(z,),secondnine='unique',freeMixed=True);fn=H/f'two-mix-{N}-{i}.json';old=json.loads(fn.read_text()) if mode=='check' else None;cert=old['cert'] if old else discover(m);margin=exact(m,cert) if cert is not None else None;doc=dict(N=N,case=i,marks=[x,y],zero=z,meta=meta,cert=cert,margin=margin)
    if mode=='check':assert doc==old
    else:fn.write_text(json.dumps(doc,separators=(',',':'))+'\n')
    print('two mixed',N,i,len(mark_pairs()),x,y,z,margin,flush=True)
if __name__=='__main__':
    b,mode,N,*indices=sys.argv[1:];print('entire double-mixed domain',mark_pairs(),flush=True)
    for i in (map(int,indices) if indices else range(len(mark_pairs()))):run(int(N),i,b,mode)
