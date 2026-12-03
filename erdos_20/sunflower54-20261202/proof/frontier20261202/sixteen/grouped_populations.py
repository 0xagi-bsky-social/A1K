"""Share physical domain propagation between many necessary grade populations."""
from pathlib import Path
from marked_partners import p,base,cells
import sys,subprocess

def build():
 s=(p/'no_peak19_hist.cpp').read_text().replace('c[0]>18','c[0]>mode').replace('assert(V==18&&mode==19);','assert(V==18&&(mode==18||mode==19));')
 s=s.replace('Grade pop{};int nodes=0;auto solve=[&](auto&& self,Dom active)->int{','''int nodes=0;set<Grade> survivors;auto solve=[&](auto&& self,Dom active,vector<Grade> pops)->int{''')
 s=s.replace('int A=aa[m],B=bb[m],target=B>=0?12312*A+3648*B:12312*(A+B)-8658*B;', '''int A=aa[m],B=bb[m],Wmin=(mode==18?12312:12228),Pmin=(mode==18?3648:3552),target=B>=0?Wmin*A+Pmin*B:Wmin*(A+B)-8658*B;''')
 a=s.index('                AssignmentBounds assignment');b=s.index('                for(int y=0;y<span;y++){',a)
 s=s[:a]+'''                int rest[19][10];for(auto& r:rest)fill(r,r+10,-1000000);vector<Grade> remain;
                for(auto& pop:pops){AssignmentBounds assignment(vector<int>(18,1),pop,mx);if(assignment.optimum<target)continue;remain.push_back(pop);
                    for(int y=0;y<span;y++)for(int d=1;d<9;d++)if(pop[d])rest[y][d]=max(rest[y][d],assignment.rest[y][d]);}
                if(remain.empty())return 0;if(remain.size()!=pops.size())changedPrice=true;pops.swap(remain);
'''+s[b:]
 s=s.replace('assignment.rest[y][t[0]-7]','rest[y][t[0]-7]')
 a=s.index('            if(changedPrice)return self');b=s.index('        res<<id',a)
 s=s[:a]+'''            if(changedPrice)return self(self,move(active),move(pops));
            if(pops.size()==1){survivors.insert(pops[0]);return 1;}
            int bestD=-1,best=-1;for(int d=1;d<9;d++){int n=0;for(auto& h:pops)n+=bool(h[d]);int score=min(n,int(pops.size())-n);if(score>best){bestD=d;best=score;}}
            vector<Grade> left,right;if(best>0){for(auto& h:pops)(h[bestD]?left:right).push_back(h);}else{
                int dmax=1,width=-1;for(int d=1;d<9;d++){auto m=minmax_element(pops.begin(),pops.end(),[&](auto& a,auto& b){return a[d]<b[d];});int w=(*m.second)[d]-(*m.first)[d];if(w>width){width=w;dmax=d;}}
                sort(pops.begin(),pops.end(),[&](auto& a,auto& b){return a[dmax]!=b[dmax]?a[dmax]<b[dmax]:a<b;});int z=pops.size()/2;left.assign(pops.begin(),pops.begin()+z);right.assign(pops.begin()+z,pops.end());}
            int hit=0;for(auto& group:{&left,&right}){bool ok=true;Dom sub=active;array<int,10> can{};for(auto& h:*group)for(int d=1;d<9;d++)can[d]|=h[d]>0;
                for(int y=0;y<span;y++){auto& optsY=sub[y];erase_if(optsY,[&](int n){return !can[opts[y][n][0]-7];});ok&=!optsY.empty();}if(ok)hit+=self(self,move(sub),move(*group));}return hit;
        };
        ifstream profiles("'''+str(p)+'''/grouped_input_"+to_string(mode)+"_"+to_string(id)+".txt");assert(profiles);ofstream tested("'''+str(p)+'''/grouped_output_"+to_string(mode)+"_"+to_string(id)+".txt");assert(tested);vector<Grade> allH;Grade h;
        while(profiles>>h[0]){assert(h[0]==0);for(int d=1;d<10;d++)assert(profiles>>h[d]);allH.push_back(h);}auto rank=[](const Grade& h){int mask=0;for(int d=1;d<9;d++)if(h[d])mask|=1<<d;return mask;};
        sort(allH.begin(),allH.end(),[&](auto& a,auto& b){return rank(a)!=rank(b)?rank(a)<rank(b):a<b;});int at=0;
        while(at<int(allH.size())){int end=min(at+96,int(allH.size()));vector<Grade> group(allH.begin()+at,allH.begin()+end);array<bool,10> use{};
            for(auto& h:group)for(int j=0;j<10;j++)use[j]|=h[j]>0;Dom start=dom;bool ok=feasible;
            for(int y=0;y<span;y++){auto& r=start[y];erase_if(r,[&](int n){return !use[opts[y][n][0]-7];});ok&=!r.empty();}if(ok)solve(solve,move(start),group);
            for(auto& h:group){tested<<int(survivors.count(h));for(int n:h)tested<<' '<<n;tested<<endl;}at=end;cerr<<"root "<<id<<" tested "<<at<<" kept "<<survivors.size()<<endl;}
        int answer=survivors.size()>0;zeros+=!answer;open+=answer;cout<<"root "<<id<<" profiles "<<allH.size()<<" remain "<<survivors.size()<<endl;
'''+s[b:]
 (p/'grouped_populations.cpp').write_text(s);subprocess.run(['g++','-O3','-std=c++20','-march=native',p/'grouped_populations.cpp','-o',p/'grouped_populations'],check=True)
def run(mode,ids):
 for i in ids:
  if mode==18:
   import time,re
   for iteration in range(1500):
    status=re.search(rf'^result {i} examined 1461 open (\d+)$',(p/'no_peak19_assignment.log').read_text(),re.M)
    if status:break
    time.sleep(1)
   assert status and sum(1 for _ in(p/f'no_peak19_marked_{i}.out').open())==int(status[1]);
  a=(p/f'no_peak19_marked_{i}.out') if mode==18 else p/'spectra_surviving.txt';hs=[tuple(map(int,l.split()[:10]))for l in a.open()];hs=[h for h in hs if not h[0]and 8*h[1]+9*h[2]<=55];(p/f'grouped_input_{mode}_{i}.txt').write_text(''.join(' '.join(map(str,h))+'\n'for h in hs))
 batch=p/f'grouped_batch_{mode}.txt';batch.write_text(''.join(f'{i} 1\n'for i in ids));subprocess.run([p/'grouped_populations','18',str(mode),base/'tokens.txt',base/'all_links.txt',cells,batch,p/f'grouped_ends_{mode}.txt'],check=True)
if __name__=='__main__':
 if sys.argv[1]=='build':build()
 else:run(int(sys.argv[1]),list(map(int,sys.argv[2:])))
