"""Exact two-star traversal for the two actual support sizes at order 55 and maximum 14."""
from pathlib import Path
import hashlib, os, re, subprocess, sys
here=Path(__file__).resolve().parent
prev=here.parents[1]/'frontier20261127';raw=prev.parent/'frontier20261120_push/next'
src=prev/'board18_general'
def change(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b)
def compile_solver(v):
    s=(src/'pair18.cpp').read_text()
    s=change(s,'#include <algorithm>','#include <algorithm>\n#include <cstdint>')
    s=change(s,'constexpr int lowestPartner=11;','constexpr int lowestPartner=9;')
    s=change(s,'if(n==55)edges=min(edges,546);','if(n==55)edges=min(edges,544);')
    s=change(s,'if(limit>62)return false;','if(limit>60)return false;')
    s=change(s,'N==56&&V==18&&D==14&&8<=minimumLower()&&minimumLower()<=minimumUpper()&&minimumUpper()<=12',
                 'N==55&&(V==17||V==18)&&D==14&&minimumLower()==9&&minimumUpper()==12')
    s=change(s,'struct Search {','#include "anchor16.hpp"\nstruct Search {\n    Anchor16 anchor;')
    s=change(s,'F.clear();A.clear();cross.clear();',
        f'anchor.setup("{here}/anchor{v}.txt",f,1<<point);\n        F.clear();A.clear();cross.clear();')
    s=change(s,'compatible++;','compatible++;if(!anchor.anchor(H,u,mapping,q))continue;')
    s=change(s,'if(capacity(live,fixed)','if(anchor.full(fixed,D) && capacity(live,fixed)')
    c=here/f'search{v}.cpp';c.write_text(s)
    flags=(src/'build_higher18.py').read_text().split("flags='")[1].split("'.split")[0].split()
    flags[0]=f'BOARD_SIZE={v}';flags.append('SEGMENT_JOURNAL');assert 'TRACK_SHORE_PRICES' not in flags
    (here/f'flags{v}.txt').write_text(' '.join(flags)+'\n')
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(src),'-I'+str(raw),
                    '-I'+str(prev/'single16/reciprocal18'),*['-D'+f for f in flags],c,'-o',here/f'search{v}'],check=True)
def sequence(v):
    roots=[]
    for l in (raw/'all_links.txt').open():
        d,*rs=map(int,l.split())
        if d==14:
            w=3*d*d+sum(6 if not(a&b) else -2 if (a&b).bit_count()==2 else 0 for j,a in enumerate(rs) for b in rs[:j])
            roots.append((w,len(roots),max(rs).bit_length()))
    assert len(roots)==200
    return [i for w,i,k in sorted(roots) if k<v]
def run(v,ids):
    board=prev/f'board{v}_general';exe=here/f'search{v}'
    files=[exe,here/f'anchor{v}.txt',*(board/f for f in ('all_links.txt',f'all_two_marks{v}.txt',f'roles_two_marks{v}.txt','role_score_low.txt'))]
    key=hashlib.sha256(b''.join(hashlib.sha256(f.read_bytes()).digest() for f in files)).hexdigest()
    results=here/f'board{v}';results.mkdir(exist_ok=True)
    term=re.compile(r'result 55 14 (\d+) -1 threshold \d+ alignments \d+ pruned \d+ leaves \d+ colored \d+ open (\d+) peak pool \d+')
    for i in ids:
        f=results/f'{i}_{key[:16]}.out';sg=f.with_suffix('.segments')
        if f.is_file() and (lines:=f.read_text().splitlines()) and term.fullmatch(lines[-1]):continue
        header=f'{key} 55 14 {i} -1'
        if not sg.exists():sg.write_text(header+'\n')
        print('begin physical root',i,flush=True)
        with f.open('w') as dest:
            subprocess.run([exe,'55','14',str(i),'-1'],cwd=board,stdout=dest,check=True,
                env=dict(os.environ,SUN18_MINIMUM_LOWER='9',SUN18_MINIMUM_UPPER='12',
                         SUNFLOWER_SEGMENT_FILE=str(sg),SUNFLOWER_SEGMENT_KEY=header))
        line=f.read_text().splitlines()[-1];m=term.fullmatch(line);assert m and int(m[1])==i
        print(line,flush=True)
if __name__=='__main__':
    v=int(sys.argv[1]);assert v in (17,18)
    if sys.argv[2]=='build':compile_solver(v)
    else:run(v,list(map(int,sys.argv[2:])) if sys.argv[2]!='all' else sequence(v))
