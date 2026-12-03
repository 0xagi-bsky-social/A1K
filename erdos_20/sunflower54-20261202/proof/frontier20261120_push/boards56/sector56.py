"""Fix the complete mixed two-by-two sector for a single point of degree twenty."""
from fullstars56 import *
from itertools import permutations
BASE=P.parent/'frontier20261107/research/target56/intersecting_cap/p10'
@cache
def relabel(f):
    for p in permutations(range(6)):
        if {im(t,p) for t in f}==set(F):return p
    raise AssertionError(f)
def marks(board,mask):
    if not board:return ()
    row=list(map(int,(BASE/'stars1.txt').read_text().splitlines()[board-1].split()));m=row[1];Y,Z=row[2+m:12+m],row[12+m:];a,b=relabel(tuple(Y)),relabel(tuple(Z));return tuple(im(t&63,a)|(im(t>>6,b)<<6) for j,t in enumerate(row[2:2+m]) if mask>>j&1)
def cases(N):
    rec=[json.loads(l) for l in (BASE/'all_weighted.jsonl').read_text().splitlines()];return [(0,0)]+[(r['board'],r['mask']) for r in rec if r['upper']>=N]
def go(N,board,mask,binary,mode,join):
    marked=marks(board,mask);m,meta=initial(20,N,binary,join=join,marked=marked);fn=H/f'sector56-{N}-{board}-{mask}-join{int(join)}.json';old=json.loads(fn.read_text()) if mode=='check' else None;print('sector built',N,board,mask,meta,flush=True);cert=old['cert'] if old else discover(m);margin=exact(m,cert) if cert is not None else None;doc=dict(members=N,board=board,mask=mask,join=join,marked=marked,meta=meta,cert=cert,margin=margin);doc=json.loads(json.dumps(doc));
    if mode=='check':assert doc==old
    else:fn.write_text(json.dumps(doc,separators=(',',':'))+'\n')
    print('N56 SECTOR',N,board,mask,join,margin,flush=True)
if __name__=='__main__':
    bv=sys.argv[1];mode=sys.argv[2];N=int(sys.argv[3]);join=bool(int(sys.argv[4]));want=list(map(int,sys.argv[5:]))
    for b,m in cases(N):
        if not want or b in want:go(N,b,m,bv,mode,join)
