"""Verify exact row corner orientation and aggregate full-link weights at an eight-site."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).resolve().parent
s=(p/'grade8_cross.cpp').read_text()
def replace(old,new):
    global s
    assert s.count(old)==1,old
    s=s.replace(old,new)
replace('array<set<T>,512> choices;', 'array<set<T>,512> choices,oriented;')
replace('choices[pack(typ)].insert(other);','''choices[pack(typ)].insert(other);
            T tagged;for(int j=0;j<3;j++){int y=p[j],w=(D[y]*8+marks[y][x]);for(int h=0;h<3;h++)if(h!=j)w=8*w+marks[y][p[h]];tagged[j]=w;}
            oriented[pack(typ)].insert(tagged);''')
replace('vector<Vec> lowLinks;', '''auto weight=[](const Vec& k){int w=3*int(k.size()*k.size());for(int i=0;i<int(k.size());i++)for(int j=0;j<i;j++){int z=popcount(unsigned(k[i]&k[j]));w+=(z==0?6:z==2?-2:0);}return w;};
    array<int,16> maxW{};vector<Vec> lowLinks;''')
replace('if(d<11||d>15||span>=V)continue;', 'if(d>=8&&d<=15&&span<V)maxW[d]=max(maxW[d],weight(k));if(d<11||d>15||span>=V)continue;')
replace('using Option=array<int,26>;', 'using Option=array<int,35>;')
replace('set<Option> unique;','map<Option,int> unique;')
replace('value[1+f[i]]=code;','''value[1+f[i]]=code;
                        const int ai=f[i],R=(1<<role.x)|(1<<maplet[n[0]])|(1<<maplet[n[1]]);
                        auto tag=[&](int at){int m=1<<at,v=0;for(int e:star.k)if(e!=R)v+=int((e&R)==m)+4*int((e&R)==(R^m));return v;};
                        int w=star.d*8+tag(role.x);for(int z:face[ai])if(z!=y)w=w*8+tag(maplet[z]);value[26+ai]=w;''')
replace('unique.insert(value);','''auto& best=unique[value];best=max(best,weight(star.k));''')
replace('opts[y].assign(unique.begin(),unique.end());','''for(auto& [t,w]:unique){auto opt=t;opt[34]=w;opts[y].push_back(opt);}''')
replace('for(auto t:rowOptions[i])if(can[0].count', 'for(auto t:rowOptions[i])if(can[0].count')
a='                for(int y=0;y<span;y++)for(int z:verts(near[y]))'
replace(a,'''                for(int i=0;i<8;i++){auto ys=face[i];array<set<int>,3> can,support;
                    for(int j=0;j<3;j++)for(int n:active[ys[j]])can[j].insert(opts[ys[j]][n][26+i]);
                    for(auto t:oriented[typ[i]])if(can[0].count(t[0])&&can[1].count(t[1])&&can[2].count(t[2]))for(int j=0;j<3;j++)support[j].insert(t[j]);
                    for(int j=0;j<3;j++){int y=ys[j];auto& pool=active[y];auto end=remove_if(pool.begin(),pool.end(),[&](int n){return !support[j].count(opts[y][n][26+i]);});
                        if(end!=pool.end()){pool.erase(end,pool.end());changed=true;}if(pool.empty())return 0;}}
'''+a)
replace('            int picked=-1;', '''            array<array<int,16>,17> ws{};for(int y=0;y<V-1;y++){if(y>=span){ws[y]=maxW;continue;}
                for(int i:active[y]){auto& opt=opts[y][i];ws[y][opt[0]]=max(ws[y][opt[0]],opt[34]);}}
            const int deficit=15*(V-1)+8-220,bad=-100000;
            array<array<int,65>,7> dp,next;for(auto& r:dp)r.fill(bad);dp[0][0]=weight(k);
            for(int y=0;y<V-1;y++){for(auto& r:next)r.fill(bad);for(int d=8;d<=15;d++)if(ws[y][d])
                    for(int h=0;h+(d==15)<=6;h++)for(int j=0;j+15-d<=deficit;j++)if(dp[h][j]!=bad)
                        next[h+(d==15)][j+15-d]=max(next[h+(d==15)][j+15-d],dp[h][j]+ws[y][d]);dp=next;}
            bool enough=false;for(int h=1;h<=6;h++)if(dp[h][deficit]>=11952)enough=true;if(!enough)return 0;
            int picked=-1;''')
replace('if(++nodes>10000)','if(++nodes>50000)')
src=p/'ordered_eight.cpp';exe=src.with_suffix('')
if sys.argv[1]=='build':
    src.write_text(s);subprocess.run(['g++','-O3','-std=c++20',str(src),'-o',str(exe)],check=True)
else:
    v=int(sys.argv[1]);q=p.parents[1]/'frontier20261120_push/next'
    subprocess.run([exe,str(v),'0',q/'tokens.txt',q/'all_links.txt',p/'cells15_peakcap3.bin',p/f'cross8_cap3_{v}.txt',p/f'ordered8_{v}.txt'],check=True)
