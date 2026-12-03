"""Full two-sided P10+P8a trace model after the all-support exclusions for the other sites and the empty trace."""
from nine_nine import H,modules,replay_no20
import sys,json
def run(side,check):
    a,b=modules(check,True,1)
    m,meta=b.build(18,55,'/tmp/sf_single20_proj','/tmp/sf_single20_flagproj',zero=() if side<0 else (side,),sideblocks=True,freeMixed=True,ext8=True)
    print('P10+P8a side',side,'meta',meta,flush=True);p=H/f'p10p8a_{side}.json'
    cert=json.loads(p.read_text())['cert'] if check else b.discover(m)
    gap=None if cert is None else replay_no20.math_cost(m,cert)
    if check:assert gap==b.exact(m,cert)==json.loads(p.read_text())['gap']
    else:p.write_text(json.dumps(dict(cert=cert,gap=gap,meta=meta),separators=(',',':'))+'\n')
    print('P10+P8a side',side,'integer margin',gap,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),'--check' in sys.argv)
