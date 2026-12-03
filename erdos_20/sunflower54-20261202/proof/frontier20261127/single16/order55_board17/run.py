"""Durable exact search for each of the thirty-seven sixteen-links on seventeen sites."""
from build import here,old,board
import hashlib,os,subprocess,sys,time
files=[here/'board17',here/'exact.txt',here/'roles.txt',*(board/s for s in ('role_score_low.txt','pairwide_links.txt','reciprocal_15.txt','reciprocal_15_graphs.txt','extended_tables/reciprocal_15_corners.txt','extended_tables/reciprocal_15_weights.txt','edge_scores.txt'))]
key=hashlib.sha256(b''.join(hashlib.sha256(p.read_bytes()).digest() for p in files)).hexdigest()
weights=[]
for l in (old/'pairwide_links.txt').open():
    d,*r=map(int,l.split())
    if d!=16:continue
    w=3*d*d+sum(6 if not (a&b) else -2 if (a&b).bit_count()==2 else 0 for j,a in enumerate(r) for b in r[:j])
    weights.append((w,len(weights)))
order=list(map(int,sys.argv[1:])) or [i for w,i in sorted(weights)];assert len(weights)==37
for i in order:
    out=here/f'55_17_16_{i}_{key[:12]}';sg=out.with_suffix('.segments');header=f'{key} 55 16 {i} -1'
    if not sg.exists():sg.write_text(header+'\n')
    t=time.time();print('starting',i,'weight',weights[i][0],flush=True)
    with out.with_suffix('.out').open('w') as f:
        subprocess.run([str(here/'board17'),'55','16',str(i),'-1'],cwd=board,stdout=f,check=True,env=dict(os.environ,SUNFLOWER_SEGMENT_FILE=str(sg),SUNFLOWER_SEGMENT_KEY=header))
    print(out.with_suffix('.out').read_text().splitlines()[-1],'wall',round(time.time()-t),flush=True)
