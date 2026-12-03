"""Separate the six complete branches around a degree-nineteen point."""
from pathlib import Path
import json,sys
H=Path(__file__).resolve().parent;sys.path.insert(0,str(H.parent/'single20'))
from price import modules,OLD,replay_no20
from interior56 import setups
def run(which,check=False):
    a,b=modules();bundle=[]
    if check:
        text=''.join(s+'\n' for s in replay_no20.independent_input().splitlines() if int(s.split()[0])<=15)
        a.input_data=lambda:text;b.input_data=a.input_data
    if which in ('s0','s1'):
        side=int(which[1]);m,meta=b.build(19,55,'/tmp/sf_single20_proj','/tmp/sf_single20_flagproj',zero=(side,),sideblocks=True,freeMixed=True,ext8=True)
        bundle=[(which,m,meta)]
    else:
        for j,(marks,zero) in enumerate(setups(19)):
            if len(marks)==2:
                m,meta=a.initial(19,55,'/tmp/sf_single20_proj',join=False,interior=marks,secondnine='unique',freeMixed=True)
                bundle.append((f'both{j}',m,meta))
    for key,m,meta in bundle:
        path=H/f'{key}.json';print(key,'variables',m[0],len(m[1]),'hulls',[len(z[1]) for z in m[2]],flush=True)
        cert=json.loads(path.read_text())['cert'] if check else b.discover(m)
        gap=None if cert is None else replay_no20.math_cost(m,cert)
        if check:assert gap==json.loads(path.read_text())['gap']
        else:path.write_text(json.dumps(dict(case=key,cert=cert,gap=gap,meta=meta),separators=(',',':'))+'\n')
        print(key,'exact margin',gap,flush=True)
if __name__=='__main__':run(sys.argv[1],'--check' in sys.argv)
