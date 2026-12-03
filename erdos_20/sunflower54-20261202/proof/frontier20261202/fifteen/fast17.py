"""Traverse only marked partner stars supported by the fifteen simultaneously propagated root rows."""
from pathlib import Path
import hashlib,os,re,subprocess,sys,time
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261127';b=q/'board17_general';exe=p/'fast17'
def build():
 s=(p/'isolated_board17.cpp').read_text();dh=(p/'isolated_donor.hpp').read_text()
 dh=dh.replace('const std::vector<int>& marked){','const std::vector<int>& marked,const vector<vector<unsigned>>& permitted){')
 a='for(int i:root.roles)if(kind[i]==k){';assert a in dh;dh=dh.replace(a,'for(int i:root.roles)if(kind[i]==k&&(permitted[i][&t-all.data()]>>u&1)){')
 (p/'fast17_donor.hpp').write_text(dh)
 def edit(a,b):
  nonlocal s
  assert s.count(a)==1,a;s=s.replace(a,b)
 edit('isolated_donor.hpp','fast17_donor.hpp')
 edit('    DegreeDomains degrees;','    DegreeDomains degrees;vector<vector<unsigned>> permitted;')
 edit('        D=root.d;','''        permitted.assign(V,vector<unsigned>(all.size()));ifstream inMarked(getenv("SUNFLOWER_MARKED_DOMAIN"));assert(inMarked);string line;bool terminal=false,any=false;
        while(getline(inMarked,line)){assert(!terminal);istringstream t(line);string word;t>>word;
            if(word=="complete"||word=="excluded"){int n;t>>n;assert(n==index);if(word=="excluded")assert(!any);terminal=true;continue;}
            int a=stoi(word),h,u;t>>h>>u;assert(t&&a>=0&&a<V-1&&h>=0&&h<int(all.size())&&u>=0&&u<all[h].span);permitted[a][h]|=1u<<u;any=true;}
        assert(terminal);
        D=root.d;''')
 edit('role_cover17.txt','cover521.txt')
 edit('for(int u:h.roles){\n                        int m=0,n=0;', 'for(int u:h.roles){\n                        if(!(permitted[i][&h-all.data()]>>u&1))continue;\n                        int m=0,n=0;')
 edit('donor.select(root,N,ecap,MATE_CAP,partner,marked);','donor.select(root,N,ecap,MATE_CAP,partner,marked,permitted);')
 edit('if(!donor.required.count({i,h.d,DonorSelection::weight(h)}))continue;','if(!permitted[i][&h-all.data()]||!donor.required.count({i,h.d,DonorSelection::weight(h)}))continue;')
 edit('for(int u:h.roles)match(h,u);','for(int u:h.roles)if(permitted[i][&h-all.data()]>>u&1)match(h,u);')
 src=exe.with_suffix('.cpp');src.write_text(s)
 flags=(p/'degreecover55_17.flags').read_text().split();subprocess.run(['g++','-std=c++20','-O3','-DMATE_CAP=19','-march=native',*['-I'+str(j)for j in(q/'board18_general',q/'single16',q/'single16/reciprocal18',q.parent/'frontier20261120_push/next')],*['-D'+f for f in flags],str(src),'-o',str(exe)],check=True)
def completed():
 done=set();rx=re.compile(r'result 55 15 (\d+) -1 threshold \d+ alignments \d+ pruned \d+ leaves \d+ colored \d+ open 0 peak pool \d+\s*$')
 for pat in ('55_17_*_*.out','no_pair_17_*_*.out','fast17_*_*.out'):
  for f in p.glob(pat):
   t=rx.search(f.read_text())
   if t:done.add(int(t[1]))
 return done
def run(items):
 receipt=hashlib.sha256()
 files=[exe,p/'cover521.txt',p/'cells55_m15_d19.bin',p/'anchor55_15.txt',*(b/f for f in ('pairwide_links.txt','all_two_marks17.txt','roles_two_marks17.txt','role_score_low.txt','edge_scores.txt','reciprocal_15.txt','reciprocal_15_graphs.txt')),*(b/'extended_tables'/f for f in('reciprocal_15_corners.txt','reciprocal_15_weights.txt'))]
 for f in files:
  with f.open('rb')as s:
   for chunk in iter(lambda:s.read(1<<20),b''):receipt.update(chunk)
 todo=set(items);unrestricted=items==list(range(67))
 while todo:
  if unrestricted:todo-=completed()
  if not todo:break
  seen=False
  for i in sorted(todo):
   role=p/f'marked_domains17_{i}.txt'
   if not role.is_file():continue
   raw=role.read_bytes()
   if raw.splitlines()[-1:] not in ([f'complete {i}'.encode()],[f'excluded {i}'.encode()]):continue
   seen=True;key0=receipt.copy();key0.update(raw);h=key0.hexdigest();base=p/f'fast17_{i}_{h[:12]}';out=base.with_suffix('.out');seg=base.with_suffix('.segments');key=f'{h} 55 15 {i} -1'
   if not seg.exists():seg.write_text(key+'\n')
   print('begin',i,'templates',len(raw.splitlines())-1,flush=True)
   with out.open('w')as fp:subprocess.run([exe,'55','15',str(i),'-1'],cwd=b,stdout=fp,env=dict(os.environ,SUN18_MINIMUM_LOWER='9',SUN18_MINIMUM_UPPER='12',SUNFLOWER_MARKED_DOMAIN=str(role),SUNFLOWER_SEGMENT_KEY=key,SUNFLOWER_SEGMENT_FILE=str(seg)),check=True)
   line=out.read_text().splitlines()[-1];assert line.startswith(f'result 55 15 {i} -1 ');print(line,flush=True);todo.remove(i);break
  if not seen:time.sleep(3)
if __name__=='__main__':
 if sys.argv[1]=='build':build()
 else:run(list(range(67))if sys.argv[1]=='all' else list(map(int,sys.argv[1:])))
