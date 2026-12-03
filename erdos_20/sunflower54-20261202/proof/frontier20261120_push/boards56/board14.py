"""One extra site beyond the complete 19- or 20-star."""
from fullstars56 import *
def run(d,N,bin,mode,j,unique):
    m,meta=initial(d,N,bin,join=j,secondnine='unique' if unique else True,support14=True);fn=H/f'board14-{N}-{d}-j{int(j)}-u{int(unique)}.json';old=json.loads(fn.read_text()) if mode=='check' else None;cert=old['cert'] if old else discover(m);margin=exact(m,cert) if cert is not None else None;doc=dict(d=d,N=N,join=j,unique=unique,meta=meta,cert=cert,margin=margin)
    if mode=='check':assert old==doc
    else:fn.write_text(json.dumps(doc,separators=(',',':'))+'\n')
    print('SUPPORT14',N,d,j,unique,margin,flush=True)
if __name__=='__main__':
    bin,mode,N,d,j,u=sys.argv[1:];run(int(d),int(N),bin,mode,bool(int(j)),bool(int(u)))
