from pathlib import Path
import subprocess
p=Path(__file__).resolve().parent;other=p.parent/'parallel_triples'
s=(other/'layer.hpp').read_text()
i=s.index('            int d=graphDeficit[h];');j=s.index('\n        }\n        return int(poolBits.count())>=wanted;',i)
s=s[:i]+'''            int need=(h==0?18:19)-graphDeficit[h];
            int meets=int((poolBits&hits[h]).count()),misses=int(poolBits.count())-meets;
            if(need<0||need>wanted||need>misses||wanted-need>meets)return false;
            if(!need)poolBits&=hits[h];else if(need==wanted)poolBits&=~hits[h];'''+s[j:]
(p/'frame.hpp').write_text(s)
base=(other/'layer.cpp').read_text().split('int main(int argc')[0].replace('"layer.hpp"','"frame.hpp"')
src=base+'''int main(int argc,char**argv){assert(argc==3);ifstream in(argv[1]);ofstream out(argv[2]);assert(in&&out);
int i=0,hi=1<<(V-1);for(string l;getline(in,l);){istringstream line(l);int id,r;line>>id;vector<int> F,options;while(line>>r)F.push_back(r);
for(unsigned x=15;x<unsigned(hi);){unsigned b=x&-x,up=x+b,next=up+(((x^up)/b)>>2);
 if((x&F[0])&&find(F.begin(),F.end(),x)==F.end()){
  bool good=true;for(int t=0;t<int(F.size())&&good;t++)for(int u=0;u<t;u++)if(sf(x,F[u],F[t])){good=false;break;}
  if(good)options.push_back(x);
 }x=next;}
 bool yes=false;long long nodes=0;
 auto check=[&](auto&tail){yes=tail.possible(F,options,55-int(F.size()),13);nodes=tail.nodes;if(yes){out<<"witness ";for(int x:tail.fixed)out<<x<<' ';out<<endl;}};
 '''+'else '.join(f'if(options.size()<={n}){{n{n}::ExactTail t;check(t);}} ' for n in (96,192,384,768,1536,3060))+'''else assert(false);
 out<<i++<<' '<<id<<' '<<options.size()<<' '<<nodes<<' '<<yes<<'\\n';if(yes)return 42;
}cout<<"closed frames "<<i<<endl;}
'''
(p/'frame.cpp').write_text(src)
for v,d in ((17,15),(18,16),(18,15)):
 out=p/f'frame{v}'
 if v==17 or d==16:subprocess.run(['g++','-std=c++20','-O3','-march=native','-DDYNAMIC_TAIL','-DFAST_TAIL_COUNTS',f'-DBOARD={v}',p/'frame.cpp','-o',out],check=True)
 subprocess.run([out,p/f'frames_{v}_{d}.txt',p/f'frame_exact_{v}_{d}.out'],check=True)
