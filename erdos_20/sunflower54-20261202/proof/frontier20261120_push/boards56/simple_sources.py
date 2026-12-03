"""Small direct prices for both internal sides, without any mixed sector bound."""
from fullstars56 import *
from interior56 import setups
def run(d,N,bin,mode):
    for i,(marks,zero) in enumerate(setups(d)):
        if len(marks)!=2:continue
        m,meta=initial(d,N,bin,join=False,interior=marks,secondnine='unique',freeMixed=True)
        fn=H/f'simple-sides-{d}-{N}-{i}.json';old=json.loads(fn.read_text()) if mode=='check' else None;cert=old['cert'] if old else discover(m);margin=exact(m,cert) if cert is not None else None;doc=dict(d=d,N=N,marks=list(marks),meta=meta,cert=cert,margin=margin)
        if mode=='check':assert doc==old
        else:fn.write_text(json.dumps(doc,separators=(',',':'))+'\n')
        print('direct two-side price',d,N,i,margin,flush=True)
if __name__=='__main__':run(int(sys.argv[3]),int(sys.argv[4]),sys.argv[1],sys.argv[2])
