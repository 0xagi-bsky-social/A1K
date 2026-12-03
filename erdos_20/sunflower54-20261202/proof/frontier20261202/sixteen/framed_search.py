"""Within each verified donor-cost group restrict the common-row counts before tail alignment."""
import os
import hashlib
import subprocess
import sys
from coverage import here,ord17,rec,b18,digest
from descend import compile_cpp

def build():
    s=(here/'covered.cpp').read_text()
    old='struct Search {';assert s.count(old)==1;s=s.replace(old,'#include "root_frames.hpp"\nstruct Search { RootFrames rootframes;')
    old='        const char* donor_file=getenv("SUNFLOWER_ROOT_COVER");';assert s.count(old)==1;s=s.replace(old,'        rootframes.load();\n'+old)
    old='        marked=root.roles;';assert s.count(old)==1
    s=s.replace(old,'''        for(auto k:rootframes.donor)assert(donor.required.count(k));
        donor.required=rootframes.donor;
        marked=root.roles;''')
    old='            compatible++;if(!shared55.anchors';assert s.count(old)==1
    s=s.replace(old,'            if(!rootframes.allows(q,F,H,u,mapping,secondWeight))continue;\n'+old)
    f=here/'framed.cpp';f.write_text(s)
    compile_cpp(f,(here/'order55_11.flags').read_text().split())

def run(root):
    from local_donors import verify
    from anchor_frames import build as frames
    verify(root);frame=here/f'frames_{root}.txt';cover=here/f'donors_{root}.txt'
    if not frame.exists():frames(root)
    exe=here/'framed'
    files=[exe,cover,frame,here/'exact55.txt',here/'roles55.txt',here/'domain55.txt',ord17/'anchor_pair19.txt',
           ord17/'shared_pair19.txt',b18/'role_score_low.txt',b18/'all_links.txt',rec/'edge_scores.txt',
           *(rec/f'reciprocal_15{x}.txt' for x in ('','_graphs','_corners','_weights'))]
    key=hashlib.sha256(b''.join(digest(f) for f in files)).hexdigest()
    token=f'{key} 55 16 {root} -1';prefix=here/f'framed_{root}_{key[:12]}';seg=prefix.with_suffix('.segments')
    if not seg.exists():seg.write_text(token+'\n')
    print('start',root,flush=True)
    with prefix.with_suffix('.out').open('w') as out:
        subprocess.run([exe,'55','16',str(root),'-1'],cwd=b18,stdout=out,check=True,env=dict(os.environ,
           SUN18_MINIMUM_LOWER='6',SUN18_MINIMUM_UPPER='12',SUNFLOWER_ROOT_COVER=str(cover),
           SUNFLOWER_ROOT_FRAMES=str(frame),SUNFLOWER_SEGMENT_FILE=str(seg),SUNFLOWER_SEGMENT_KEY=token))
    print(prefix.with_suffix('.out').read_text().splitlines()[-1],flush=True)

if __name__=='__main__':
    for a in sys.argv[1:]:
        if a=='build':build()
        else:run(int(a))
