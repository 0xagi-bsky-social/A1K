"""Export actual rooted-star weights and their sixteen individual incidence contributions."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).resolve().parent;q=p.parent/'sixteen';raw=p.parents[1]/'frontier20261120_push/next'
s=(q/'joint_partners.cpp').read_text().replace('Vec degree;','Vec degree,score;')
s=s.replace('degree.push_back(a[0]);','''degree.push_back(a[0]);int rep=0,dbl=0;for(int i=1;i<4;i++){rep+=a[i]/4;dbl+=a[i]%4;}score.push_back(3*(2*a[0]-1-rep-dbl)-rep);''')
s=s.replace('min_element(D,D+4)<7','min_element(D,D+4)<8').replace('if(d<7||d>15','if(d<8||d>15')
s=s.replace('constexpr int modes=6;int alpha[modes]={1,0,1,1,4,2},beta[modes]={0,1,1,4,1,3};','constexpr int modes=9;int alpha[modes]={1,0,1,1,4,2,1,2,4},beta[modes]={0,1,1,4,1,3,-1,-1,-3};')
s=s.replace('aa*(12228-weight(k))+bb*(3552-weight(k))-other','222*(55*aa+16*bb)+18*min(aa,aa+bb)-(aa+bb)*weight(k)-other')
s=s.replace('for(int d=7;d<=15;d++)','for(int d=8;d<=15;d++)').replace('int lo=16+7*','int lo=16+8*')
start=s.index('            ofstream mark(');end=s.index('        };int answer=',start)
s=s[:start]+'''            ofstream out("'''+str(p)+'''/domain_"+to_string(id)+".txt");assert(out);
            out<<id<<" "<<span<<" "<<weight(k);for(int t:k){int z=0,b=0;for(int r:k){int n=popcount(unsigned(r&t));z+=n==0;b+=n==2;}out<<" "<<3*(16+z)-b;}out<<"\\n";
            for(int y=0;y<17;y++){
                set<array<int,18>> rows;
                if(y<span){for(int n:active[y]){auto t=opts[y][n];array<int,18> z{};z[0]=t[0];z[1]=t[50];for(int i:flags[y])z[2+i]=score.at(t[1+i]/8);assert(accumulate(z.begin()+2,z.end(),0)==donate[y][n]);rows.insert(z);}}
                else for(int d=8;d<=15;d++){array<int,18> z{};z[0]=d;z[1]=maxW[d];rows.insert(z);}
                out<<"site "<<y<<" "<<rows.size()<<"\\n";for(auto& r:rows){for(auto v:r)out<<v<<" ";out<<"\\n";}
            }
            ofstream pairout("'''+str(p)+'''/compat_"+to_string(id)+".txt");assert(pairout);
            for(int a=0;a<16;a++){
                auto ys=face[a];map<int,int> grade;
                for(int j=0;j<3;j++)for(int n:active[ys[j]])grade[opts[ys[j]][n][34+a]]=opts[ys[j]][n][0];
                set<T> tuple;
                for(auto t:oriented[typ[a]])if(grade.count(t[0])&&grade.count(t[1])&&grade.count(t[2]))tuple.insert({grade[t[0]],grade[t[1]],grade[t[2]]});
                pairout<<"row "<<ys[0]<<" "<<ys[1]<<" "<<ys[2]<<" "<<tuple.size()<<"\\n";for(auto t:tuple)pairout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\\n";
            }
            for(int y=0;y<span;y++)for(int z:verts(near[y]))if(z>y){map<int,set<int>> left,right;set<pair<int,int>> valid;
                for(int n:active[y])left[opts[y][n][17+z]].insert(opts[y][n][0]);for(int n:active[z])right[opts[z][n][17+y]].insert(opts[z][n][0]);
                for(auto&[k,dl]:left)if(right.count(k))for(int a:dl)for(int b:right[k])valid.insert({a,b});
                pairout<<"pair "<<y<<" "<<z<<" "<<valid.size()<<"\\n";for(auto[a,b]:valid)pairout<<a<<" "<<b<<"\\n";}
            return 1;
'''+s[end:]
a=s.index('if(!answer){ofstream mark(');b=s.index('zeros+=',a)
s=s[:a]+'if(!answer){ofstream o("'+str(p)+'/domain_"+to_string(id)+".txt");o<<"excluded "<<id<<endl;}'+s[b:]
s=s.replace('#include <algorithm>','#include <algorithm>\n#include <numeric>')
if __name__=='__main__':
 if sys.argv[1]=='build':
  f=p/'export.cpp';f.write_text(s);subprocess.run(['g++','-O3','-march=native','-std=c++20',f,'-o',p/'export'],check=True)
 else:
  ids=list(map(int,sys.argv[1:]));f=p/'jobs';f.write_text(''.join(f'{i} 1\n'for i in ids));subprocess.run([p/'export','18','19',raw/'tokens.txt',raw/'all_links.txt',p.parents[1]/'frontier20261127/triple_moments/cells_55_16_18.bin',f,p/'out.txt'],check=True)
