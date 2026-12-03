"""Use local mate upper bounds with a separate accounting for centered and global moments."""
from pathlib import Path
import hashlib
import os
import subprocess
import sys
from coverage import here,rec,b18,ord17,digest
from descend import compile_cpp,replace_once

def build():
    s=(here/'framed.cpp').read_text()
    reps=[('#include "root_frames.hpp"','#include "root_frames.hpp"\n#include "mate_bounds.hpp"'),
          ('struct Search { RootFrames rootframes;','struct Search { RootFrames rootframes;LocalMateBounds localMate;'),
          ('        rootframes.load();','        rootframes.load();localMate.load();'),
          ('firstMateLimit[i]=shoreLimit(F,p,A[i],missedRoot[i]);','firstMateLimit[i]=localMate.cap[A[i]];assert(localMate.miss[A[i]]==missedRoot[i]);'),
          ('mateLimit=shoreLimit(F,p,r,popcount(dis));','mateLimit=localMate.cap[r];assert(localMate.miss[r]==popcount(dis));'),
          ('6*(PartialMarkPrices::b[j]+PartialMarkPrices::c[j])*shared55.totalLoss;',
           '6*(PartialMarkPrices::b[j]+PartialMarkPrices::c[j])*shared55.totalLoss+6*PartialMarkPrices::a[j]*max(0,shared55.totalLoss-12);'),
          (',Cost bound\n#endif\n                        )->void{',',Cost bound,int forcedLoss\n#endif\n                        )->void{'),
          ('int t=q|move(r);fixed.push_back(t);live&=allow[t];','''int t=q|move(r);fixed.push_back(t);live&=allow[t];
                    int delta=20-localMate.cap[t],extra=max(0,forcedLoss+delta-12)-max(0,forcedLoss-12);
                    forcedLoss+=delta;
                    for(int j=0;j<PartialMarkPrices::count;j++){
                        bound[j]-=6*(PartialMarkPrices::a[j]*extra+PartialMarkPrices::c[j]*delta);
                        if(bound[j]<priceFloor[j]){pruned++;fixed.resize(base);return;}
                    }'''),
          ('                    if(capacity(live,fixed)','''                    const int rawGlobal=bound[0]+6*max(0,forcedLoss-12);
                    if(localMate.possible(live,fixed,A,D,need,rawGlobal)&&capacity(live,fixed)'''),
          ('                                     ,bound[0]','                                     ,rawGlobal'),
          ('                  ,anchorUpper\n','                  ,anchorUpper,shared55.totalLoss\n')]
    assert s.count("self(self,depth+1,free^bit,live,child);")==2
    s=s.replace("self(self,depth+1,free^bit,live,child);","self(self,depth+1,free^bit,live,child,forcedLoss);")
    for old,new in reps:s=replace_once(s,old,new)
    target=here/'capped.cpp';target.write_text(s);compile_cpp(target,(here/'order55_11.flags').read_text().split())

def run(i):
    from anchor_frames import build as frames
    from local_donors import verify
    verify(i);f=here/f'frames_{i}.txt';c=here/f'donors_{i}.txt';m=here/f'mate_bound_{i}.txt'
    if not f.exists():frames(i)
    exe=here/'capped';files=[exe,c,f,m,here/'exact55.txt',here/'roles55.txt',here/'domain55.txt',ord17/'anchor_pair19.txt',ord17/'shared_pair19.txt',
             b18/'role_score_low.txt',b18/'all_links.txt',rec/'edge_scores.txt',*(rec/f'reciprocal_15{x}.txt' for x in ('','_graphs','_corners','_weights'))]
    h=hashlib.sha256(b''.join(digest(x) for x in files)).hexdigest();tag=f'{h} 55 16 {i} -1'
    prefix=here/f'capped_{i}_{h[:12]}';sg=prefix.with_suffix('.segments')
    if not sg.exists():sg.write_text(tag+'\n')
    print('start',i,flush=True)
    with prefix.with_suffix('.out').open('w') as out:
        subprocess.run([exe,'55','16',str(i),'-1'],cwd=b18,stdout=out,check=True,env=dict(os.environ,
           SUN18_MINIMUM_LOWER='6',SUN18_MINIMUM_UPPER='12',SUNFLOWER_ROOT_COVER=str(c),SUNFLOWER_ROOT_FRAMES=str(f),
           SUNFLOWER_MATE_BOUNDS=str(m),SUNFLOWER_SEGMENT_FILE=str(sg),SUNFLOWER_SEGMENT_KEY=tag))
    print(prefix.with_suffix('.out').read_text().splitlines()[-1],flush=True)

if __name__=='__main__':
    for a in sys.argv[1:]:
        if a=='build':build()
        else:run(int(a))
