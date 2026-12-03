"""Recover all possible marked physical partners after joint propagation on the fifteen root members."""
from pathlib import Path
import sys,subprocess
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261120_push/next'
s=(p/'first19.cpp').read_text().replace('if(++nodes>300)return 2;','++nodes;')
def edit(a,b):
 global s
 assert s.count(a)==1,a;s=s.replace(a,b)
edit('vector<Vec> lowLinks;', '''map<Vec,int> phys;vector<int> physicalWeight;
    {ifstream file("'''+str(q/'pairwide_links.txt')+'''");assert(file);for(string line;getline(file,line);){istringstream in(line);int d;in>>d;Vec k(d);for(auto& r:k)in>>r;sort(k.begin(),k.end());int i=physicalWeight.size();phys[k]=i;physicalWeight.push_back(weight(k));}}
    vector<int> physicalId;vector<Vec> lowLinks;''')
edit('int id=highLinks.size();highLinks.push_back({k,d});','int id=highLinks.size();highLinks.push_back({k,d});auto sorted=k;sort(sorted.begin(),sorted.end());physicalId.push_back(d>=12?phys.at(sorted):-1);')
edit('array<vector<Option>,17> opts;', 'array<vector<Option>,17> opts;array<vector<Vec>,17> origins;array<vector<int>,17> donate;')
edit('map<Option,int> unique;', 'map<Option,int> unique;map<Option,Vec> origin;map<Option,int> charge;')
m='auto& best=unique[value];best=max(best,weight(star.k));'
edit(m,m+'''if(physicalId[role.ix]>=0)origin[value].push_back(32*physicalId[role.ix]+role.x);
                    int front=0;for(int t:star.k)if(t>>role.x&1){front+=3*star.d;for(int r:star.k){int b=popcount(unsigned(r&t));front+=(b==0?3:b==2?-1:0);}}
                    charge[value]=front;''')
edit('opts[y].push_back(opt);','''opts[y].push_back(opt);auto& o=origin[t];sort(o.begin(),o.end());o.erase(unique_copy(o.begin(),o.end(),o.begin()),o.end());origins[y].push_back(move(o));donate[y].push_back(charge[t]);''')
# Avoid calling overlapping unique_copy. The map itself is named unique in this block.
s=s.replace('o.erase(unique_copy(o.begin(),o.end(),o.begin()),o.end());','o.erase(std::unique(o.begin(),o.end()),o.end());')
a=s.index('            array<array<int,16>,17> ws{};');b=s.index('        };int answer=feasible?',a)
s=s[:a]+'''            constexpr int modes=6;int alpha[modes]={1,0,1,1,4,2},beta[modes]={0,1,1,4,1,3};
            array<array<array<int,16>,17>,modes> thresholds{};bool priceCut=false;
            for(int m=0;m<modes;m++){int aa=alpha[m],bb=beta[m];array<array<int,16>,17> mx{};for(auto& u:mx)u.fill(-1000000);
                for(int y=0;y<V-1;y++)if(y>=span){for(int d=9;d<=15;d++)if(maxW[d])mx[y][d]=aa*maxW[d];}
                    else for(int i:active[y]){auto& t=opts[y][i];mx[y][t[0]]=max(mx[y][t[0]],aa*t[48]+bb*donate[y][i]);}
                const int limit=15*V-220;
                for(int miss=0;miss<span;miss++){
                    array<array<int,64>,3> dp,nxt;for(auto& b:dp)b.fill(-1000000);dp[0][0]=0;
                    for(int y=0;y<V-1;y++)if(y!=miss){for(auto& b:nxt)b.fill(-1000000);
                        for(int d=9;d<=15;d++)if(mx[y][d]>=0)for(int h=0;h+(d==15)<=2;h++)for(int j=0;j+15-d<=limit;j++)if(dp[h][j]>=0)
                            nxt[h+(d==15)][j+15-d]=max(nxt[h+(d==15)][j+15-d],dp[h][j]+mx[y][d]);dp=nxt;}
                    for(int d=9;d<=14;d++){int other=-1000000;for(int h=0;h<=2;h++)other=max(other,dp[h][limit-15+d]);thresholds[m][miss][d]=aa*(12228-weight(k))+bb*(3330-weight(k))-other;}
                    auto& pool=active[miss];auto end=remove_if(pool.begin(),pool.end(),[&](int z){auto& t=opts[miss][z];return aa*t[48]+bb*donate[miss][z]<thresholds[m][miss][t[0]];});
                    if(end!=pool.end()){pool.erase(end,pool.end());priceCut=true;}if(pool.empty())return 0;
                }
            }
            if(priceCut)return self(self,active);
            ofstream mark("'''+str(p)+'''/marked_domains17_"+to_string(id)+".txt");assert(mark);
            for(int y=0;y<span;y++){set<int> keep;
                for(int z:active[y]){auto& t=opts[y][z];for(int c:origins[y][z]){bool ok=true;int w=physicalWeight[c/32];
                    for(int m=0;m<modes;m++)if(alpha[m]*w+beta[m]*donate[y][z]<thresholds[m][y][t[0]])ok=false;if(ok)keep.insert(c);}}
                for(int c:keep)mark<<y<<" "<<c/32<<" "<<c%32<<"\\n";}
            mark<<"complete "<<id<<"\\n";return 1;
'''+s[b:]
a='int answer=feasible?solve(solve,dom):0;zeros+=';edit(a,'''int answer=feasible?solve(solve,dom):0;if(!answer){ofstream mark("'''+str(p)+'''/marked_domains17_"+to_string(id)+".txt");mark<<"excluded "<<id<<"\\n";}zeros+=''')
s=s.replace('signed','signed')
exe=p/'role_domains17'
if sys.argv[1]=='build':
 f=exe.with_suffix('.cpp');f.write_text(s);subprocess.run(['g++','-std=c++20','-O3',str(f),'-o',str(exe)],check=True)
else:
 ordered=[int(i)for i in sys.argv[1:]] if sys.argv[1]!='all' else list(range(67))
 todo=[i for i in ordered if not(p/f'marked_domains17_{i}.txt').exists()or not any(k in (p/f'marked_domains17_{i}.txt').read_text().splitlines()[-1:] for k in (f'complete {i}',f'excluded {i}'))];batch=p/'role_domains17_wanted.txt';batch.write_text(''.join(f'{i} 1\n'for i in todo))
 subprocess.run([exe,'17','0',q/'tokens.txt',q/'all_links.txt',p/'cells55_m15_d19_c1.bin',batch,p/'role_domains17_trace.txt'],check=True)
