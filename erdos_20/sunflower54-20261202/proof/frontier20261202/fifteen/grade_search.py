"""Add shared-corner degree synchronization and partial-star degree masks to each placement."""
from pathlib import Path
import subprocess,sys,hashlib,os
here=Path(__file__).resolve().parent
q=here.parents[1]/'frontier20261127'
v=int(sys.argv[1]);assert v in (17,18)
if sys.argv[2]=='build':
    s=(here/f'degreecover55_{v}.cpp').read_text()
    def edit(a,b):
        global s
        assert s.count(a)==1,a
        s=s.replace(a,b)
    edit('struct Search {','''#include "degree_domains.hpp"
struct Search {
    DegreeDomains degrees;''')
    inp=str(q/'triple_moments/cells_55_15_18.bin')
    edit('        anchor15.setup(',f'        degrees.setup(f,"{inp}");\n        anchor15.setup(')
    edit('            if(!eligible)continue;', '''            if(!eligible)continue;
            if(!degrees.check(H,u,mapping,q,anchor15,firstSlice,qproj,commonVertex,qcommon,firstWeight,secondWeight))continue;''')
    edit('            if(can[j]<lo[j]', '''            int degreeFloor=deg[j]+must[j],degreeCeiling=deg[j]+can[j];
            unsigned supported=degrees.allowed[j]&((1u<<(min(16,degreeCeiling)+1))-1);
            if(degreeFloor>15||!(supported>>degreeFloor))return false;
            if(can[j]<lo[j]''')
    edit('minimumLower()==6&&minimumUpper()==12' if v==17 else 'minimumLower()==7&&minimumUpper()==12','minimumLower()>=6&&minimumLower()<=7&&minimumUpper()==12')
    src=here/f'grades55_{v}.cpp';src.write_text(s);flags=(here/f'degreecover55_{v}.flags').read_text().split()
    exe=here/f'grades55_{v}'
    subprocess.run(['g++','-std=c++20','-O3','-march=native',*['-I'+str(z)for z in (q/'board18_general',q/'single16',q/'single16/reciprocal18',q.parent/'frontier20261120_push/next')],*['-D'+f for f in flags],str(src),'-o',str(exe)],check=True)
else:
    a=(here/'at55.py').read_text().replace("'forced55' if forced","'grades55' if forced").replace('mandatory.txt',f'role_cover{v}.txt')
    a=a.replace("SUN18_MINIMUM_LOWER='6'","SUN18_MINIMUM_LOWER='7'")
    a=a.replace('    if forced:inputs.append', '''    inputs.append(q/'triple_moments/cells_55_15_18.bin')
    if forced:inputs.append''')
    sys.argv+=['--forced','--coupled']
    exec(compile(a,str(here/'at55.py'),'exec'),{'__file__':str(here/'at55.py'),'__name__':'__main__'})
