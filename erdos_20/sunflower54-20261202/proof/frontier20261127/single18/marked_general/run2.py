"""The marked-row price model on twelve or thirteen ordinary sites and their actual common graphs."""
from templates2 import H,TOP,M,role,sides,side_options
from pathlib import Path
import sys,types
def build():
    s=(M/'run.py').read_text()
    s=s.replace('known=tuple(f|1<<12 for f in F)+(u,v)','nsite=max(F).bit_length();known=tuple(f|1<<nsite for f in F)+(u,v)').replace('range(12)','range(nsite)').replace('for t in range(32)','for t in range(1<<len(labs))')
    s=s.replace('if point_known>=0:z.remove(point_known)','if point_known>=0:\n                    if point_known not in z:continue\n                    z.remove(point_known)')
    module=types.ModuleType('general_two_internal');module.__file__=str(M/'run.py');exec(compile(s,module.__file__,'exec'),module.__dict__)
    module.H=H;module.sides=sides;module.side_options=side_options;module.role=role;return module
if __name__=='__main__':
    a=int(sys.argv[1]);build().run(a,list(map(int,[x for x in sys.argv[2:] if not x.startswith('--')])),'--check' in sys.argv)
