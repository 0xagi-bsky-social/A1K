"""Run the complete framed search with ternary constraints from the donor's own rows."""
import os
import hashlib
import subprocess
import sys
from coverage import here,ord17,rec,b18,digest
from descend import compile_cpp,replace_once
from priority_search import choose
from anchor_frames import build as frame_table
from row_consistency import load_root


def build():
    s=(here/'capped.cpp').read_text()
    s=replace_once(s,'#include "mate_bounds.hpp"','#include "mate_bounds.hpp"\n#include "secondary_gate.hpp"')
    s=replace_once(s,'LocalMateBounds localMate;','LocalMateBounds localMate;SecondaryGate secondary;')
    s=replace_once(s,'rootframes.load();localMate.load();','rootframes.load();localMate.load();secondary.load();')
    s=replace_once(s,'        auto sorted=H.f;sort(sorted.begin(),sorted.end());array<int,V> equiv{};',
                   '        secondary.prepare(q,H,u);\n        auto sorted=H.f;sort(sorted.begin(),sorted.end());array<int,V> equiv{};')
    s=replace_once(s,'            if(!eligible)continue;','            if(!eligible)continue;\n            auto constrainedImages=imageMask;\n            if(!secondary.reduce(H,u,q,labels,mapping,constrainedImages))continue;')
    s=replace_once(s,'                    allowed&=imageMask[x];','                    allowed&=constrainedImages[x];')
    for low in (11,12):
        f=here/f'secondary{low}.cpp';f.write_text(s);compile_cpp(f,(here/f'order55_{low}.flags').read_text().split())


def run(i):
    key,cover,g=choose(i);stem=key+'_' if key else '';f=here/f'{stem}frames_{i}.txt';m=here/f'mate_bound_{i}.txt';state=here/f'secondary_{i}.bin'
    if not f.exists():frame_table(i,kind=key)
    low=11 if g==11 else 12;exe=here/f'secondary{low}'
    files=[exe,cover,f,m,state,here/'exact55.txt',here/'roles55.txt',here/'domain55.txt',ord17/'anchor_pair19.txt',ord17/'shared_pair19.txt',
           b18/'role_score_low.txt',b18/('all_links.txt' if low==11 else 'pairwide_links.txt'),rec/'edge_scores.txt',
           *(rec/f'reciprocal_15{x}.txt' for x in ('','_graphs','_corners','_weights'))]
    h=hashlib.sha256(b''.join(digest(x) for x in files)).hexdigest();tag=f'{h} 55 16 {i} -1'
    prefix=here/f'second_{i}_{h[:12]}';sg=prefix.with_suffix('.segments')
    if not sg.exists():sg.write_text(tag+'\n')
    prefix.with_suffix('.inputs').write_text(''.join(str(v)+'\n' for v in files))
    print('start',i,'donors',key,'lowest',low,flush=True);load_root.cache_clear()
    with prefix.with_suffix('.out').open('w') as out:
        subprocess.run([exe,'55','16',str(i),'-1'],cwd=b18,stdout=out,check=True,env=dict(os.environ,
                       SUN18_MINIMUM_LOWER='6',SUN18_MINIMUM_UPPER='12',SUNFLOWER_ROOT_COVER=str(cover),SUNFLOWER_ROOT_FRAMES=str(f),
                       SUNFLOWER_MATE_BOUNDS=str(m),SUNFLOWER_SECONDARY_ROWS=str(state),SUNFLOWER_SEGMENT_FILE=str(sg),SUNFLOWER_SEGMENT_KEY=tag))
    print(prefix.with_suffix('.out').read_text().splitlines()[-1],flush=True)

if __name__=='__main__':
    for a in sys.argv[1:]:
        if a=='build':build()
        else:run(int(a))
