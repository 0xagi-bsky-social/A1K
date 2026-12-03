"""Empty-side degree-eighteen obstructions with a partly visible same-side point-link graph."""
from nine_nine import H,modules,replay_no20
import json,sys
def run(idx,side,check,turan,corners,ban,residual,dense):
    assert idx in (0,1,2,3) and side in (-1,0,1,2);a,b=modules(check,True,idx,turan,corners,ban,residual,dense)
    m,meta=b.build(18,55,'/tmp/sf18_general_ordinary','/tmp/sf18_general_flags',zero=() if side<0 else (0,1) if side==2 else (side,),sideblocks=True,freeMixed=True,ext8=True)
    print('built',idx,side,meta,flush=True);fn=H/('generic_'+str(idx)+'_'+str(side)+('_turan' if turan else '')+('_corner' if corners else '')+('_singles' if ban else '')+('_residual' if residual else '')+('_dense' if dense else '')+'.json')
    from discovery import instrument
    cert=json.loads(fn.read_text())['cert'] if check else instrument(b.discover,fn.with_suffix('.active.json'))(m);gap=None if cert is None else replay_no20.math_cost(m,cert)
    if check:assert gap==b.exact(m,cert)==json.loads(fn.read_text())['gap']
    else:fn.write_text(json.dumps(dict(cert=cert,meta=meta,gap=gap),separators=(',',':'))+'\n')
    print('root',idx,'empty side',side,'integer margin',gap,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),'--check' in sys.argv,'--turan' in sys.argv,'--corner' in sys.argv,'--singles' in sys.argv,'--residual' in sys.argv,'--dense' in sys.argv)
