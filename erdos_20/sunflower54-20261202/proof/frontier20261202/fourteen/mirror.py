from search import here,src,raw,prev,change
from polar_solver import run
import subprocess,sys
def build(v):
    name='cohigh' if v==18 else 'cohigh17'
    s=(here/(name+'.cpp')).read_text()
    s=change(s,'struct Search {','#include "mirror.hpp"\nstruct Search {\n    MirrorAnchor mirror;')
    s=change(s,'        co=cross.size();','        mirror.root(f,q);\n        co=cross.size();')
    s=change(s,'        auto labels=verts(mask),images=verts(actual);','        mirror.prepare(H,u);\n        auto labels=verts(mask),images=verts(actual);')
    s=change(s,'                    int t=q|move(r);fixed.push_back(t);','                    if(!mirror.accepts(r,mapping,anchor)){pruned++;fixed.resize(base);return;}\n                    int t=q|move(r);fixed.push_back(t);')
    c=here/f'mirror{v}.cpp';c.write_text(s)
    flags=(here/(name+'.flags')).read_text().split()
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(src),'-I'+str(raw),'-I'+str(prev/'single16/reciprocal18'),*['-D'+f for f in flags],c,'-o',here/f'mirror{v}'],check=True)
if __name__=='__main__':
    v=int(sys.argv[1]);assert v in (17,18)
    if sys.argv[2]=='build':build(v)
    else:run(v,list(map(int,sys.argv[2:])),False,engine='mirror')
