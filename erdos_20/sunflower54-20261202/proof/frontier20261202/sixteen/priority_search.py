"""Serial complete search using the smallest certified donor family available for each root."""
from pathlib import Path
from collections import defaultdict
import hashlib
import os
import subprocess
import sys
from coverage import here,b18,rec,ord17,digest
from descend import compile_cpp
from local_donors import table,verify
from anchor_frames import build as frame_table
from row_consistency import trial,load_root


def build():
    compile_cpp(here/'capped12.cpp',(here/'order55_12.flags').read_text().split())


def choose(i):
    orbit,costs,_=table(i);opts=[]
    for key in ('','high','priced'):
        suffix=key+'_' if key else '';f=here/f'{suffix}donors_{i}.txt'
        if not f.exists():continue
        tags=[tuple(map(int,l.split())) for l in f.open()]
        grade=min(t[1] for t in tags);price=sum(costs[t] for t in tags)
        # Degree eleven uses a much larger link catalogue and several
        # long-running alignments observed in ordinary traversals.
        opts.append((price*(3 if grade==11 else 1),key,f,tags,grade))
    assert opts
    _,key,f,ts,g=min(opts)
    if key=='priced':
        from reprice import RowPrice
        p=RowPrice(i);bans=defaultdict(list)
        for v,d,w in ts:bans[v].append(2048*d+w)
        removed=[bans[orbit[j]] if j<len(orbit) else [] for j in range(17)]
        z=p.ceiling(trial(i,15,True,ban=removed,force_high=True))
        assert z<18480*p.unit
        print('verified repriced cover',i,len(ts),z,p.unit,flush=True)
    else:verify(i,key=='high')
    return key,f,g


def run(i):
    key,cover,g=choose(i);stem=key+'_' if key else '';f=here/f'{stem}frames_{i}.txt';m=here/f'mate_bound_{i}.txt'
    if not f.exists():frame_table(i,kind=key)
    low=11 if g==11 else 12;exe=here/('capped' if low==11 else 'capped12')
    if not exe.exists():raise RuntimeError(str(exe))
    files=[exe,cover,f,m,here/'exact55.txt',here/'roles55.txt',here/'domain55.txt',ord17/'anchor_pair19.txt',ord17/'shared_pair19.txt',
           b18/'role_score_low.txt',b18/('all_links.txt' if low==11 else 'pairwide_links.txt'),rec/'edge_scores.txt',
           *(rec/f'reciprocal_15{x}.txt' for x in ('','_graphs','_corners','_weights'))]
    h=hashlib.sha256(b''.join(digest(x) for x in files)).hexdigest();tag=f'{h} 55 16 {i} -1'
    prefix=here/f'priority_{i}_{h[:12]}';sg=prefix.with_suffix('.segments')
    if not sg.exists():sg.write_text(tag+'\n')
    (prefix.with_suffix('.inputs')).write_text(''.join(str(v)+'\n' for v in files))
    print('start',i,'donors',key,'lowest',low,flush=True)
    load_root.cache_clear()
    with prefix.with_suffix('.out').open('w') as out:
        subprocess.run([exe,'55','16',str(i),'-1'],cwd=b18,stdout=out,check=True,env=dict(os.environ,
            SUN18_MINIMUM_LOWER='6',SUN18_MINIMUM_UPPER='12',SUNFLOWER_ROOT_COVER=str(cover),SUNFLOWER_ROOT_FRAMES=str(f),
            SUNFLOWER_MATE_BOUNDS=str(m),SUNFLOWER_SEGMENT_FILE=str(sg),SUNFLOWER_SEGMENT_KEY=tag))
    print(prefix.with_suffix('.out').read_text().splitlines()[-1],flush=True)

if __name__=='__main__':
    for a in sys.argv[1:]:
        if a=='build':
            (here/'capped12.cpp').write_bytes((here/'capped.cpp').read_bytes());build()
        else:run(int(a))
