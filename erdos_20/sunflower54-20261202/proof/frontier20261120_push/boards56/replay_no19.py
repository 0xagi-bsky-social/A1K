"""Reconstruct all four two-side positive placements and both remaining flags at N56."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import json
from replay_no20 import H,math_cost,independent_input
import flag56,fullstars56
from interior56 import setups
def main():
    fullstars56.input_data=independent_input
    with TemporaryDirectory() as tmp:
        tmp=Path(tmp);base=tmp/'project';flags=tmp/'flags'
        for src,exe in [('project56.cpp',base),('flag_project.cpp',flags)]:run(['g++','-std=c++20','-O3',str(H/src),'-o',str(exe)],check=True)
        for i,(fixed,zeros) in enumerate(setups(19)):
            if len(fixed)!=2:continue
            rec=json.loads((H/f'interior56-56-19-{i}-join0.json').read_text())
            orig=fullstars56.input_data
            # The earlier two-internal prices allowed complete 17-links as a relaxation.
            def direct17():return orig()+''.join('17 '+row+'\n' for row in (H.parent/'next/nine/eligible_17.txt').read_text().splitlines())
            fullstars56.input_data=direct17
            fullstars56.projections.cache_clear()
            m,meta=fullstars56.initial(19,56,base,join=False,interior=fixed,zero_sides=zeros);gap=math_cost(m,rec['cert']);assert gap==rec['margin']>0
            fullstars56.input_data=orig
            print('two internal rows',i,gap,flush=True)
        fullstars56.projections.cache_clear()
        for s in (0,1):
            tag='e8' if s else '';rec=json.loads((H/f'flagz{s}side{tag}-56-19-j0-b-1-m0.json').read_text())
            m,meta=flag56.build(19,56,base,flags,zero=(s,),sideblocks=True,ext8=bool(s))
            assert json.loads(json.dumps(meta))==rec['meta'];gap=math_cost(m,rec['cert']);assert gap==rec['margin']>0;print('empty side',s,'integer gap',gap,'variables',m[0],'base constraints',len(m[1]),flush=True)
    print('N56 all single-19 branches replayed',flush=True)
if __name__=='__main__':main()
