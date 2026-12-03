"""Glue all complete pair projections on named cores of the surviving degree-eight links."""
from pathlib import Path
import subprocess,itertools,sys
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261120_push/next'
raw=(p/'core8.py').read_text().split("src=here/'core8.cpp';")[0]
raw=raw.replace('(here/\'grade8_cross.cpp\').read_text()',"(here/'nineteen_eight.cpp').read_text()").replace("unique.insert(value);","auto& best=unique[value];best=max(best,weight(star.k));")
env={'__file__':str(p/'core8.py'),'__name__':'__main__'};exec(raw,env);s=env['orig']
s=s.replace('int core=stoi(getenv("SUNFLOWER_SATELLITE_CORE"));','int core=0;set<int> exhausted;')
s=s.replace('in>>id>>status;if(status==0)continue;','in>>id>>status>>core;if(status==0||exhausted.count(id))continue;')
t='res<<id<<" "<<answer<<" "<<nodes<<"\\n";res.flush();'
assert t in s
s=s.replace(t,'res<<id<<" "<<core<<" "<<answer<<" "<<nodes<<"\\n";res.flush();if(!answer)exhausted.insert(id);')
a=s.index('word.push_back(-shape(graph));');b=s.index('                        auto [it,added]=intern',a)
s=s[:a]+'''vector<Vec> parts;int un=0;array<int,17> adj{};for(int e:graph){auto v=verts(e);adj[v[0]]|=1<<v[1];adj[v[1]]|=1<<v[0];un|=e;}
                        while(un){int seed=un&-un,front=seed,comp=0;while(front){comp|=front;int nx=0;for(int i:verts(front))nx|=adj[i];front=nx&~comp;}un&=~comp;
                            int starts=0;for(int i:verts(comp)){assert(popcount(unsigned(adj[i]))<=2);if(popcount(unsigned(adj[i]))==1)starts|=1<<i;}
                            bool cycle=!starts;if(cycle)starts=comp;Vec best;
                            for(int i:verts(starts))for(int j:verts(adj[i])){Vec path{int(cycle),int(popcount(unsigned(comp))),color[i]};int last=i,at=j;
                                while(at!=i){path.push_back(color[at]);int rest=adj[at]&~(1<<last);if(!rest)break;int next=countr_zero(unsigned(rest));last=at;at=next;}
                                if(best.empty()||path<best)best=path;}parts.push_back(best);}
                        sort(parts.begin(),parts.end());for(auto& c:parts){word.push_back(-1);word.insert(word.end(),c.begin(),c.end());}
'''+s[b:]
src=p/'core19.cpp';exe=src.with_suffix('')
if sys.argv[1]=='build':
 src.write_text(s);subprocess.run(['g++','-O3','-std=c++20',str(src),'-o',str(exe)],check=True)
else:
 v=int(sys.argv[1]);limit=int(sys.argv[2]);ks=[list(map(int,l.split()[1:]))for l in (q/'all_links.txt').open()if l.startswith('8 ')];todo=[]
 for l in (p/f'nineteen8_{v}.txt').open():
  i,status,_=map(int,l.split())
  if not status or i in (587,6940):continue
  K=ks[i];span=max(K).bit_length();near=[set(t for t in range(span)if y!=t and any((r&(1<<t|1<<y))==(1<<t|1<<y)for r in K))for y in range(span)]
  options=[]
  for n in (4,5,6,7):
   for a in itertools.combinations(range(span),n):
    A=set(a);miss=[len(A-{t}-near[t])for t in a]
    if max(miss)>1:continue
    m=sum(1<<t for t in a);rows=sum((r&m)==r for r in K);options.append((-n,-rows,sum(miss),m))
  options.sort();todo.extend((i,1,m)for _,_,__,m in options[:limit])
 data=p/f'core19_{v}_{limit}.in';out=p/f'core19_{v}_{limit}.txt';data.write_text(''.join(' '.join(map(str,x))+'\n' for x in todo))
 subprocess.run([exe,str(v),'0',q/'tokens.txt',q/'all_links.txt',p/'cells55_m15_d19.bin',data,out],check=True)
