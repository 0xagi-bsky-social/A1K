"""Run and resume individual exact-order, exact-support, degree-seventeen root enumerations."""
from pathlib import Path
import hashlib,subprocess,os,sys
here=Path(__file__).resolve().parent;front=here.parents[2];board=front/'board17_general'
paths=[here/'root17board',here/'exact.txt',here/'role.txt',*(board/s for s in ('pairwide_links.txt','role_score_low.txt','reciprocal_14.txt','reciprocal_14_graphs.txt','extended_tables/reciprocal_14_weights.txt','extended_tables/reciprocal_14_corners.txt','edge_scores.txt'))]
sig=hashlib.sha256(b''.join(hashlib.sha256(p.read_bytes()).digest() for p in paths)).hexdigest()
for idx in map(int,sys.argv[1:]):
    name=f'17sites_55_{idx}_{sig[:12]}';note=here/(name+'.segments');stamp=f'{sig} 55 17 {idx} -1'
    if not note.exists():note.write_text(stamp+'\n')
    env=dict(os.environ,SUNFLOWER_SEGMENT_FILE=str(note),SUNFLOWER_SEGMENT_KEY=stamp)
    with (here/(name+'.out')).open('w') as f:
        proc=subprocess.run([str(here/'root17board'),'55','17',str(idx),'-1'],cwd=board,env=env,text=True,stdout=f,check=True)
    print(idx,(here/(name+'.out')).read_text().splitlines()[-1],flush=True)
