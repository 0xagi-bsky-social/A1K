"""Journal the 55-member, eighteen-site physical searches by root, binary and input digest."""
from pathlib import Path
import hashlib,subprocess,os,sys,time
here=Path(__file__).resolve().parent;board=here.parents[2]/'board18_general'
target=sys.argv[1];flag=target!='root18board'
paths=[here/target,here/'exact.txt',here/'role.txt',board/('pairwide_links.txt' if target.endswith('12') else 'all_links.txt'),board/'role_score_low.txt']
if flag:paths.extend((here/'board_cubes.txt',here.parents[3]/'frontier20261120_push/next/tokens.txt'))
if target.startswith(('reciprocal','mirror')):
    paths.extend(here/name for name in ['reciprocal_14.txt','reciprocal_14_corners.txt','reciprocal_14_graphs.txt','reciprocal_14_weights.txt','edge_scores.txt'])
stamp=hashlib.sha256(b''.join(hashlib.sha256(p.read_bytes()).digest() for p in paths)).hexdigest()
for idx in map(int,sys.argv[2:]):
    start=time.time()
    fn=here/f'18sites_55_{idx}_{stamp[:12]}';seg=fn.with_suffix('.segments');key=f'{stamp} 55 17 {idx} -1'
    if not seg.exists():seg.write_text(key+'\n')
    env=dict(os.environ,SUN18_MINIMUM_LOWER='8',SUN18_MINIMUM_UPPER='11',SUNFLOWER_SEGMENT_FILE=str(seg),SUNFLOWER_SEGMENT_KEY=key)
    with fn.with_suffix('.out').open('w') as out:
        subprocess.run([str(here/target),'55','17',str(idx),'-1'],env=env,cwd=board,stdout=out,text=True,check=True)
    result=fn.with_suffix('.out').read_text().splitlines()[-1];print(idx,result,'wall seconds',round(time.time()-start),flush=True)
