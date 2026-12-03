"""Lift only independently supported physical partner marks on the full eighteen-point board."""
from coverage import here,base,b18,ord17,rec,key,digest
from descend import compile_cpp
from pathlib import Path
import os,sys,json,subprocess
from frame_cover import verify
from refine_slices import make
from check_pointed import checked

def build():
 a=(here/'global19_shared.hpp').read_text().replace('>=12216-W','>=12228-W');(here/'participant_shared.hpp').write_text(a)
 for low in (11,12):
  s=(here/f'global19_{low}.cpp').read_text().replace('global19_shared.hpp','participant_shared.hpp').replace('min(edges,522)','min(edges,521)').replace('forcedLoss-1','forcedLoss-3').replace('forcedLoss+delta-1','forcedLoss+delta-3').replace('secondary.earlyTotal-1','secondary.earlyTotal-3')
  a='        rootframes.load();';b='''        std::vector<std::vector<unsigned>> permitted(V,std::vector<unsigned>(all.size()));
        {std::ifstream pfile(getenv("SUNFLOWER_MARKED_PARTNERS"));assert(pfile);int coordinate,j,u;
            while(pfile>>coordinate>>j>>u){assert(coordinate>=0&&coordinate<17&&j>=0&&j<int(all.size())&&u>=0&&u<all[j].span);permitted[coordinate][j]|=1u<<u;}assert(pfile.eof());}
'''+a;assert s.count(a)==1;s=s.replace(a,b)
  a='for(int u:h.roles)match(h,u);';assert s.count(a)==1;s=s.replace(a,'for(int u:h.roles)if(permitted[i][&h-all.data()]>>u&1)match(h,u);')
  out=here/f'participant{low}.cpp';out.write_text(s);compile_cpp(out,(here/f'order55_{low}.flags').read_text().split())

def run(i):
 cov=here/f'class_donors_{i}.txt';fr=here/f'class_frames_{i}.txt';lo=min(int(l.split()[1])for l in cov.open());low=11 if lo==11 else 12
 verify(i)
 primary=here/f'joint16_{i}.txt';raw=primary.read_text().splitlines();assert raw[-1]==f'complete {i}';binary=here/f'participant{low}';K=b18/('all_links.txt'if low==11 else'pairwide_links.txt');
 old=[tuple(map(int,l.split()))for l in (base/'all_links.txt').open()];local={tuple(map(int,l.split())):j for j,l in enumerate(K.open())}
 keep=[]
 for l in raw[:-1]:
  v,j,u=map(int,l.split());assert 0<=j<len(old) and len(old[j])==old[j][0]+1
  if old[j][0]>=low:keep.append((v,local[old[j]],u))
 point=here/f'joint_physical_{i}.txt';point.write_text(''.join('%d %d %d\n'%z for z in sorted(keep)))
 inp=make(i);selected=set().union(*(checked(k,False) for k in (9,10,11)));ref=here/f'joint_rows_{i}.txt'
 with ref.open('w') as f:
  for l in inp.open():
   x,k,g=map(int,l.split());g=min(g,19);g=min(g,18) if (i,x) in selected or k>=12 else g;print(x,k,g,file=f)
 from participant_origin import snapshot
 origin,prior,counts=snapshot(i)
 fs=[binary,cov,fr,here/f'mate_bound_{i}.txt',here/f'secondary_caps_{i}.bin',here/'exact55.txt',here/'roles55.txt',here/'domain55.txt',here/'anchor_under20.txt',ord17/'shared_pair19.txt',b18/'role_score_low.txt',K,rec/'edge_scores.txt',*(rec/f'reciprocal_15{x}.txt'for x in ('','_graphs','_corners','_weights')),prior,point,ref,primary,here/'joint_partners',base/'tokens.txt',base/'all_links.txt',here.parents[1]/'frontier20261127/triple_moments/cells_55_16_18.bin',origin]
 z=key(fs);tag=f'{z} 55 16 {i} -1';pre=here/f'jointlift_{i}_{z[:12]}';seg=pre.with_suffix('.segments');pre.with_suffix('.inputs').write_text(''.join(str(f)+'\n' for f in fs));
 if not seg.exists():seg.write_text(tag+'\n')
 with pre.with_suffix('.out').open('w') as f:
  env=dict(os.environ,SUN18_MINIMUM_LOWER='6',SUN18_MINIMUM_UPPER='12',SUNFLOWER_ROOT_COVER=str(cov),SUNFLOWER_ROOT_FRAMES=str(fr),SUNFLOWER_MATE_BOUNDS=str(fs[3]),SUNFLOWER_REFINED_ROWS=str(ref),SUNFLOWER_IMPORTED_SEGMENTS=str(prior),SUNFLOWER_SECONDARY_ROWS=str(fs[4]),SUNFLOWER_MARKED_PARTNERS=str(point),SUNFLOWER_SEGMENT_FILE=str(seg),SUNFLOWER_SEGMENT_KEY=tag)
  subprocess.run([binary,'55','16',str(i),'-1'],env=env,cwd=b18,stdout=f,check=True)
 print(pre.with_suffix('.out').read_text().splitlines()[-1],flush=True)
if __name__=='__main__':
 if sys.argv[1]=='build':build()
 else:
  for j in sys.argv[1:]:run(int(j))
