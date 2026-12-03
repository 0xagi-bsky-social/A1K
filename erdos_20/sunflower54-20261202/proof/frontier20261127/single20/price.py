"""Try the exact degree-20-root flag inequalities at 55 with the November 27 refinements."""
from functools import cache
from pathlib import Path
import json,sys,types,subprocess
H=Path(__file__).resolve().parent
OLD=H.parent.parent/'frontier20261120_push'/'boards56'
sys.path.insert(0,str(OLD))
import fullstars56,flag56,replay_no20,flag_facets
def modules():
    src=(OLD/'fullstars56.py').read_text()
    src=src.replace('range(1,18) for f in physical(d)','range(1,16) for f in physical(d)')
    src=src.replace('(16 if secondnine=="unique" else 17)','(15 if secondnine=="unique" else 17)')
    src=src.replace('(17,6,2)[k-1]-occ','(15,6,2)[k-1]-occ').replace('miss>=13','miss>=12')
    a=types.ModuleType('current_fullstar');a.__file__=str(OLD/'fullstars56.py');exec(compile(src,a.__file__,'exec'),a.__dict__)
    fs=(OLD/'flag56.py').read_text()
    fs=fs.replace('not freeMixed and N==56 and d==20','not freeMixed and N>=55 and d==20').replace('if N==56 and (','if N>=55 and (')
    fs=fs.replace('capacity=min((16,6,2,1)','capacity=min((15,6,2,1)').replace('used>=13','used>=12').replace('else 16),6,2)','else 15),6,2)')
    b=types.ModuleType('current_flags');b.__file__=str(OLD/'flag56.py');exec(compile(fs,b.__file__,'exec'),b.__dict__)
    for v in ('input_data','projections','initial','rowtables'):setattr(b,v,getattr(a,v))
    return a,b
def run(args):
    a,b=modules();tag='-'.join(args) if args else 'generic';mode=args[0];flags=args[1:]
    params=dict(zero=(0,),sideblocks=True,freeMixed=False,ext8=True,pairblocks='pairs' in flags)
    if 'empty' in flags:params.update(board=0,mask=0)
    if any(s.startswith('int') for s in flags):params['interior']=(sum(1<<i for i in [6,7,8,9]),)
    model,meta=b.build(20,55,'/tmp/sf_single20_proj','/tmp/sf_single20_flagproj',**params);print('model',meta,flush=True)
    f=H/('proof_'+'-'.join(flags or ['global'])+'.json')
    if mode=='cost':
        proof=json.loads(f.read_text())['cert']
    else:proof=b.discover(model)
    gap=None if proof is None else replay_no20.math_cost(model,proof)
    print('exact margin',gap,flush=True)
    if mode!='cost':f.write_text(json.dumps(dict(cert=proof,margin=gap,meta=meta),separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1:])
