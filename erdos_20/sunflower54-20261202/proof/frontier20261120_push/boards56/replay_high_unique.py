"""Standard-library integer replay of the unique secondary-link exclusion and 14-site corollary."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from reciprocal56 import setups
from reciprocal_block import domains
H=Path(__file__).resolve().parent
def main():
    assert [len(setups(x)) for x in (20,19)]==[1,5]
    assert not domains(1)
    with TemporaryDirectory() as t:
        exe=Path(t)/'project';run(['g++','-std=c++20','-O3',str(H/'project56.cpp'),'-o',str(exe)],check=True)
        jobs=[['reciprocal56.py',exe,'check','55','0','20','0'],['reciprocal56.py',exe,'check','55','0','19','0'],['reciprocal_block.py','check','55','1','2','3','4'],['board14.py',exe,'check','55','20','0','1'],['board14.py',exe,'check','55','19','0','0']]
        for f,*args in jobs:run(['python3',str(H/f),*map(str,args)],check=True)
    print('all five marked ranges and the two 14-site certificates replayed',flush=True)
if __name__=='__main__':main()
