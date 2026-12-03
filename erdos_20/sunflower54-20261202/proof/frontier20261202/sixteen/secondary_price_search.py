import sys
import hashlib
import os
import subprocess
from coverage import here,b18,rec,ord17,digest
from descend import compile_cpp,replace_once
from priority_search import choose
from anchor_frames import build as frame_table
from row_consistency import load_root

def build():
    for low in (11,12):
        s=(here/f'secondary{low}.cpp').read_text()
        for old,new in [
            ('#include "secondary_gate.hpp"','#include "secondary_prices.hpp"'),
            ('6*(PartialMarkPrices::b[j]+PartialMarkPrices::c[j])*shared55.totalLoss+6*PartialMarkPrices::a[j]*max(0,shared55.totalLoss-12);',
             '6*(PartialMarkPrices::b[j]+PartialMarkPrices::c[j])*shared55.totalLoss+6*PartialMarkPrices::c[j]*secondary.earlyTotal+6*PartialMarkPrices::a[j]*max(0,shared55.totalLoss+secondary.earlyTotal-12);'),
            ('int delta=20-localMate.cap[t],extra=max(0,forcedLoss+delta-12)-max(0,forcedLoss-12);',
             '''int qlimit=secondary.limit(r,mapping);
                    if(qlimit<0){pruned++;fixed.resize(base);return;}
                    int delta=20-min<int>(localMate.cap[t],qlimit)-secondary.early[r];assert(delta>=0);
                    int extra=max(0,forcedLoss+delta-12)-max(0,forcedLoss-12);'''),
            (',anchorUpper,shared55.totalLoss\n',',anchorUpper,shared55.totalLoss+secondary.earlyTotal\n')]:
            s=replace_once(s,old,new)
        f=here/f'priced{low}.cpp';f.write_text(s);compile_cpp(f,(here/f'order55_{low}.flags').read_text().split())

def run(i):
    # A frame-wise cover can be used directly. Each root-orbit class is
    # expanded to all its literal orientations before the traversal.
    if (here/f'class_keys_{i}.json').exists():
        from frame_cover import verify
        verify(i);cover=here/f'class_donors_{i}.txt';f=here/f'class_frames_{i}.txt'
        g=min(int(l.split()[1]) for l in cover.open());key='class'
    else:
        key,cover,g=choose(i);stem=key+'_' if key else '';f=here/f'{stem}frames_{i}.txt'
        if not f.exists():frame_table(i,kind=key)
    m=here/f'mate_bound_{i}.txt';state=here/f'secondary_caps_{i}.bin'
    low=11 if g==11 else 12;exe=here/f'priced{low}'
    files=[exe,cover,f,m,state,here/'exact55.txt',here/'roles55.txt',here/'domain55.txt',ord17/'anchor_pair19.txt',ord17/'shared_pair19.txt',
           b18/'role_score_low.txt',b18/('all_links.txt' if low==11 else 'pairwide_links.txt'),rec/'edge_scores.txt',
           *(rec/f'reciprocal_15{x}.txt' for x in ('','_graphs','_corners','_weights'))]
    h=hashlib.sha256(b''.join(digest(x) for x in files)).hexdigest();tag=f'{h} 55 16 {i} -1'
    prefix=here/f'shore_{i}_{h[:12]}';sg=prefix.with_suffix('.segments')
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
