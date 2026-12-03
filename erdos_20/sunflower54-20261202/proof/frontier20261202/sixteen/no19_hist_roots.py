"""Exact joint-row and pair-link propagation at a prescribed global grade population."""
from pathlib import Path
from marked_partners import p,base,cells
import subprocess,sys,json

def build():
 s=(p/'joint_partners.cpp').read_text().replace('using namespace std;','using namespace std;using Grade=array<int,10>;\n#include "assignment_bounds.hpp"').replace('c[0]>19','c[0]>18')
 a=s.index('        using Dom=array<Vec,17>');b=s.index('            ++nodes;',a)
 s=s[:a]+'''        using Dom=array<Vec,17>;Dom dom;for(int y=0;y<span;y++)for(int i=0;i<int(opts[y].size());i++)dom[y].push_back(i);
        Grade pop{};int nodes=0;auto solve=[&](auto&& self,Dom active)->int{
'''+s[b:]
 a=s.index('            constexpr int modes=6;');b=s.index('        res<<id',a)
 s=s[:a]+'''            constexpr int modes=9;int aa[modes]={1,0,1,1,4,2,1,2,3},bb[modes]={0,1,1,4,1,3,-1,-1,-2};bool changedPrice=false;
            for(int m=0;m<modes;m++){
                int A=aa[m],B=bb[m],target=B>=0?12540*A+3648*B:12540*(A+B)-8892*B;
                int mx[19][10];for(auto& a:mx)fill(a,a+10,-100000);mx[17][9]=(A+B)*weight(k);
                for(int y=0;y<17;y++)if(y>=span){for(int d=7;d<=15;d++)if(maxW[d])mx[y][d-7]=A*maxW[d];}
                    else for(int n:active[y]){auto& t=opts[y][n];int& w=mx[y][t[0]-7];w=max(w,A*t[50]+B*donate[y][n]);}
                AssignmentBounds assignment(vector<int>(18,1),pop,mx);if(assignment.optimum<target)return 0;
                for(int y=0;y<span;y++){
                    auto& pool=active[y];auto e=remove_if(pool.begin(),pool.end(),[&](int n){auto& t=opts[y][n];return assignment.rest[y][t[0]-7]+A*t[50]+B*donate[y][n]<target;});
                    if(e!=pool.end()){pool.erase(e,pool.end());changedPrice=true;}if(pool.empty())return 0;
                }
            }
            if(changedPrice)return self(self,active);return 1;
        };
        ifstream profiles("'''+str(p)+'''/no19_tasks_"+to_string(id)+".txt");assert(profiles);ofstream tested("'''+str(p)+'''/no19_physical_"+to_string(id)+".txt");assert(tested);int exam=0,no=0,yes=0;int pos;
        while(profiles>>pos){for(int& x:pop)assert(profiles>>x);assert(pop[0]==popcount(unsigned(pos)));exam++;Dom state=dom;bool ok=feasible;
            for(int y=0;y<span;y++){auto& a=state[y];erase_if(a,[&](int n){int d=opts[y][n][0];return !pop[d-7]||bool(pos>>y&1)!=(d==7);});ok&=!a.empty();}
            int z=ok?solve(solve,state):0;no+=!z;yes+=z;tested<<z<<' '<<pos;for(int v:pop)tested<<' '<<v;tested<<endl;
        }int answer=yes>0;zeros+=!answer;open+=answer;cout<<"root "<<id<<" profiles "<<exam<<" excluded "<<no<<" remaining "<<yes<<endl;
'''+s[b:]
 (p/'no19_hist_roots.cpp').write_text(s);subprocess.run(['g++','-O3','-std=c++20','-march=native',p/'no19_hist_roots.cpp','-o',p/'no19_hist_roots'],check=True)
def run(ids):
 for i in ids:
  K={tuple(map(int,l.split()[:10]))for l in(p/f'no19_marked_{i}.out').open()};seen=set();
  for h in K:
   if sum((j+7)*h[j]for j in range(3))>55:continue
   if not h[0]:seen.add((0,*h));continue
   for l in(p/f'seven_tail_{i}.txt').open():
    a,b=l.split('|');
    if tuple(map(int,a.split()))==h:seen.add((sum(1<<v for v in map(int,b.split())),*h))
  (p/f'no19_tasks_{i}.txt').write_text(''.join(' '.join(map(str,x))+'\n'for x in sorted(seen)))
 batch=p/'no19_hist_batch.txt';batch.write_text(''.join(f'{i} 1\n'for i in ids));subprocess.run([p/'no19_hist_roots','18','19',base/'tokens.txt',base/'all_links.txt',cells,batch,p/'no19_hist_terminal.txt'],check=True)
if __name__=='__main__':
 if sys.argv[1]=='build':build()
 else:run(list(map(int,sys.argv[1:])))
