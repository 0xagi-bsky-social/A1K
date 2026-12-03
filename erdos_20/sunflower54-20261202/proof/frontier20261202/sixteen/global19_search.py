"""Resume full lifted roots with disjoint, independently committed restricted computations."""
from pathlib import Path
import hashlib,json,os,subprocess,sys
from coverage import here,b18,ord17,rec,key,digest
from frame_cover import verify
from priority_search import choose
from anchor_frames import build as frame_table
from row_consistency import load_root
from descend import replace_once,compile_cpp

def readprior(i):
    meta=here/f'origin19_{i}.json'
    def collect(p):
        files=[Path(x) for x in p.with_suffix('.inputs').read_text().splitlines()]
        assert files[0].name in ('priced11','priced12','certified11','certified12') and len(files) in (17,20)
        c=key(files);assert p.name.endswith(c[:12]+'.segments')
        assert p.open().readline().strip()==f'{c} 55 16 {i} -1'
        if len(files)==20:
            from mixed_search import readprior as old_meta
            previous,ids,source,n,counts=old_meta(i);assert previous==files[17] and ids==files[18]
        return {'journal':str(p),'sha':digest(p).hex(),'input_sha':c,'files':list(map(str,files))}
    if not meta.exists():
        logs=sorted(here.glob(f'shore_{i}_*.segments'))+sorted(here.glob(f'mixed_{i}_*.segments'))
        meta.write_text(json.dumps([collect(p) for p in logs],indent=2)+'\n')
    cases=json.loads(meta.read_text());keys=set();stats=[0]*6
    for record in cases:
        p=Path(record['journal']);assert collect(p)==record
        for line in p.read_text().splitlines()[1:]:
            q,h,*n=map(int,line.split());assert (q,h) not in keys and len(n)==6 and min(n)>=0 and n[4]==0
            keys.add((q,h))
            for j in range(5):stats[j]+=n[j]
            stats[5]=max(stats[5],n[5])
    ids=here/f'origin19_keys_{i}.txt';text=''.join(f'{q} {h}\n' for q,h in sorted(keys))
    if ids.exists():assert ids.read_text()==text
    else:ids.write_text(text)
    return meta,ids,cases,len(keys),stats

def run(i):
    pre,ids,prior,nt,ct=readprior(i)
    if (here/f'class_keys_{i}.json').exists():
        verify(i);cover=here/f'class_donors_{i}.txt';frames=here/f'class_frames_{i}.txt';g=min(int(l.split()[1]) for l in cover.open())
    else:
        code,cover,g=choose(i);frames=here/(f'{code}_frames_{i}.txt' if code else f'frames_{i}.txt')
        if not frames.exists():frame_table(i,kind=code)
    low=11 if g==11 else 12
    from refine_slices import make
    refined=make(i);exe=here/f'global19_{low}';m=here/f'mate_bound_{i}.txt';c=here/f'secondary_caps_{i}.bin'
    files=[exe,cover,frames,m,c,here/'exact55.txt',here/'roles55.txt',here/'domain55.txt',here/'anchor_under20.txt',ord17/'shared_pair19.txt',
           b18/'role_score_low.txt',b18/('all_links.txt' if low==11 else 'pairwide_links.txt'),rec/'edge_scores.txt',
           *(rec/f'reciprocal_15{x}.txt' for x in ('','_graphs','_corners','_weights')),pre,ids,refined]
    for piece in prior:
        old=piece['files'];assert old[1:8]==list(map(str,files[1:8])) and old[9:17]==list(map(str,files[9:17]))
        assert old[8]==str(ord17/'anchor_pair19.txt')

    sha=key(files);tag=f'{sha} 55 16 {i} -1';prefix=here/f'max19_{i}_{sha[:12]}';seg=prefix.with_suffix('.segments')
    if not seg.exists():seg.write_text(tag+'\n')
    prefix.with_suffix('.inputs').write_text(''.join(str(x)+'\n' for x in files))
    print('starting',i,'imported whole branches',nt,'prior totals',ct,flush=True);load_root.cache_clear()
    with prefix.with_suffix('.out').open('w') as out:
        subprocess.run([exe,'55','16',str(i),'-1'],cwd=b18,stdout=out,check=True,env=dict(os.environ,
            SUN18_MINIMUM_LOWER='6',SUN18_MINIMUM_UPPER='12',SUNFLOWER_ROOT_COVER=str(cover),SUNFLOWER_ROOT_FRAMES=str(frames),
            SUNFLOWER_MATE_BOUNDS=str(m),SUNFLOWER_SECONDARY_ROWS=str(c),SUNFLOWER_IMPORTED_SEGMENTS=str(ids),SUNFLOWER_REFINED_ROWS=str(refined),
            SUNFLOWER_SEGMENT_FILE=str(seg),SUNFLOWER_SEGMENT_KEY=tag))
    print('finished remaining',i,prefix.with_suffix('.out').read_text().splitlines()[-1],flush=True)

if __name__=='__main__':
    for a in sys.argv[1:]:
        run(int(a))
