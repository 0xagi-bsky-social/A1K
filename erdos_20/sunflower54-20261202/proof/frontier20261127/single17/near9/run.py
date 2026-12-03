"""Enumerate a p-free intersecting nine in the link of a neighbor of a seventeen-point."""
from pathlib import Path
import sys,types
H=Path(__file__).resolve().parent;TOP=H.parents[1]/'single18';sys.path.insert(0,str(TOP))
def run(a,check):
    src=(TOP/'adjacent_pure_nine.py').read_text()
    src=src.replace("first=fileints(BASE/f'first_{a}.txt')","first=fileints(H.parent/f'first_{a}.txt')").replace('req=22+k','req=23+k')
    m=types.ModuleType('adjacent_seventeen_nine');m.__file__=str(TOP/'adjacent_pure_nine.py');exec(compile(src,m.__file__,'exec'),m.__dict__);m.H=H;m.run(a,check)
if __name__=='__main__':run(int(sys.argv[1]),'--check' in sys.argv)
