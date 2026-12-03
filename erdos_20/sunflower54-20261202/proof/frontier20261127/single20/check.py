"""Rebuild the degree-20 contradiction from the separately augmented physical catalogue."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess
from price import H,OLD,modules,replay_no20
def run():
    a,b=modules()
    data=''.join(s+'\n' for s in replay_no20.independent_input().splitlines() if int(s.split()[0])<=15)
    # The two high-point catalogues have independent enumerations and ordering.
    from collections import Counter
    actual=a.input_data().splitlines();other=data.splitlines()
    assert Counter(int(s.split()[0]) for s in actual)==Counter(int(s.split()[0]) for s in other)
    print('independently counted catalogue rows by degree',dict(sorted(Counter(int(s.split()[0]) for s in other).items())),flush=True)
    a.input_data=lambda:data;b.input_data=a.input_data
    with TemporaryDirectory() as tmp:
        d=Path(tmp);p=d/'first';q=d/'second'
        for source,output in [('project56.cpp',p),('flag_project.cpp',q)]:subprocess.run(['g++','-std=c++20','-O2',str(OLD/source),'-o',str(output)],check=True)
        m,meta=b.build(20,55,p,q,zero=(0,),sideblocks=True,freeMixed=False,ext8=True,pairblocks=False)
        obj=json.loads((H/'proof_global.json').read_text());assert json.loads(json.dumps(meta))==obj['meta']
        gap=replay_no20.math_cost(m,obj['cert']);assert gap==b.exact(m,obj['cert'])==obj['margin']==2480926
        print('ordinary independent positive integer margin',gap,'variables',m[0],'constraints',len(m[1]),'hull sizes',[len(z[1]) for z in m[2]],flush=True)
if __name__=='__main__':run()
