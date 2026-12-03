from pathlib import Path
p=Path(__file__).resolve().parent
s=(p/'seven_reciprocal.cpp').read_text().replace('int main(int argc', '''int vertexWeight(int t){Key a{};for(int i=0;i<3;i++){a[i]=t%8;t/=8;}int d=t,n=0,m=0;for(int k:a){n+=k/4;m+=k%4;}return 3*(2*d-1-n-m)-n;}
int wholeWeight(const V& K){int w=3*K.size()*K.size();for(int e:K)for(int f:K)w+=3*!(e&f)-(popcount(unsigned(e&f))==2);return w;}
int main(int argc''')
s=s.replace('map<int,set<Ports>> pool;', 'map<int,set<Ports>> pool;map<int,map<Ports,int>> prices;map<int,map<Ports,set<array<int,3>>>> peaks;map<V,int> outcome;')
s=s.replace('array<V,17> tokens;', 'const int w=wholeWeight(K);array<V,17> tokens;')
s=s.replace('pool[type].insert(port);','''pool[type].insert(port);if(subset+1==(1<<word.size())){
                if(d==16)peaks[type][port].insert({rank-1,j,w});else prices[type][port]=max(prices[type][port],w);
            }''')
a=s.index('++hits;V h(6);');b=s.index('return;}',a)
s=s[:a]+'''++hits;V h(5);int pw=wholeWeight(K),score=pw,charge=pw,high=-1;for(int j=0;j<17;j++)if(degree[j]){
                    h[degree[j]-12]++;for(int port:state[j])if(port)charge+=vertexWeight(port/8);
                    if(degree[j]==16)high=j;else{auto ix=prices[types[j]].find(state[j]);assert(ix!=prices[types[j]].end());score+=ix->second;}}
                assert(charge>=7*222&&(charge-7*222)%6==0);int deficit=max(3,(charge-7*222)/6);deficit+=!(deficit%2);score-=6*(deficit-3);
                assert(high>=0);auto& cfg=peaks[types[high]].at(state[high]);assert(cfg.size());for(auto [i,v,w]:cfg){V key{id,i,v};key.insert(key.end(),h.begin(),h.end());outcome[key]=max(outcome[key],score+w);}profiles.insert(h);'''+s[b:]
s=s.replace("        for(auto& z:profiles){out<<id;for(int v:z)out<<' '<<v;out<<'\\n';}","")
a=s.rindex('\n}')
s=s[:a]+'''    for(auto& [k,w]:outcome){for(int v:k)out<<v<<' ';out<<w<<'\\n';}
'''+s[a:]
(p/'seven_priced.cpp').write_text(s)
