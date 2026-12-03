// Project the exact four-set incidence cells at a seven-point onto the three
// neighbor degrees. Keep the full three marked tags and reuse a grade consistently.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <unordered_set>
#include <vector>
using namespace std;using V=vector<int>;using Key=array<int,3>;using Mask=uint64_t;
int sig(const V& K,int v){V edges,parts;for(int r:K)if(r>>v&1)edges.push_back(r^(1<<v));while(edges.size()){int m=edges.back(),n=1;edges.pop_back();for(;;){auto j=find_if(edges.begin(),edges.end(),[&](int t){return bool(m&t);});if(j==edges.end())break;m|=*j;edges.erase(j);n++;}parts.push_back(8*popcount(unsigned(m))+n);}sort(parts.begin(),parts.end());int val=0;for(int p:parts)val=64*val+p;return val;}
int tagword(int d,Key a){sort(a.begin(),a.end());return ((8*d+a[0])*8+a[1])*8+a[2];}
using Ports=array<int,7>;
int vertexWeight(int t){Key a{};for(int i=0;i<3;i++){a[i]=t%8;t/=8;}int d=t,n=0,m=0;for(int k:a){n+=k/4;m+=k%4;}return 3*(2*d-1-n-m)-n;}
int wholeWeight(const V& K){int w=3*K.size()*K.size();for(int e:K)for(int f:K)w+=3*!(e&f)-(popcount(unsigned(e&f))==2);return w;}
int main(int argc,char**argv){assert(argc==6);ifstream links(argv[1]),cells(argv[2],ios::binary),known(argv[3]);ofstream out(argv[4]);assert(links&&cells&&known&&out);set<int> admitted;int id;while(known>>id)admitted.insert(id);
    map<int,set<Ports>> pool;map<int,map<Ports,int>> prices;map<int,map<Ports,set<array<int,3>>>> peaks;map<V,int> outcome;ifstream dom(argv[5]);assert(dom);map<V,int> dmark;int d0,mark0;while(dom>>d0>>mark0){V es(d0);for(int& e:es)dom>>e;dmark[es]=mark0;}
    int rank=0;string line;set<int> admitted16{11,17,20,21,23,24,31,32,33,34,35};while(getline(links,line)){
        istringstream f(line);int d;f>>d;if(d<12||d>16)continue;V K(d);int used=0;for(int& e:K){f>>e;used|=e;}if(d==16){if(!admitted16.count(rank++))continue;}else{V es=K;sort(es.begin(),es.end());if(!dmark.at(es))continue;}
        const int w=wholeWeight(K);array<V,17> tokens;for(int e:K){Key A{},sites{};int i=0;for(int bits=e;bits;bits&=bits-1){int a=bits&-bits;sites[i]=countr_zero(unsigned(a));for(int r:K)if(r!=e){A[i]+=(r&e)==a;A[i]+=4*((r&e)==(e^a));}i++;}
            for(i=0;i<3;i++)tokens[sites[i]].push_back(8*tagword(d,A)+A[i]);}
        for(int b=used;b;b&=b-1){int j=countr_zero(unsigned(b)),type=sig(K,j);auto& word=tokens[j];assert(word.size()<=6);for(int subset=1;subset<(1<<word.size());subset++){
            Ports port{};int n=0;for(int a=0;a<int(word.size());a++)if(subset>>a&1)port[n++]=word[a];sort(port.begin(),port.begin()+n);pool[type].insert(port);if(subset+1==(1<<word.size())){
                if(d==16)peaks[type][port].insert({rank-1,j,w});else prices[type][port]=max(prices[type][port],w);
            }
        }}
    }links.clear();links.seekg(0);
    map<Key,set<Key>> rows;array<unsigned char,16>c;unsigned nrow=0;
    while(cells.read((char*)c.data(),16)){
        if(c[0]>19)continue;array<int,4>d{};for(int m=0;m<16;m++)for(int i=0;i<4;i++)if(m>>i&1)d[i]+=c[m];
        if(*min_element(d.begin(),d.end())!=7||count(d.begin(),d.end(),16)>1)continue;
        int l=find(d.begin(),d.end(),7)-d.begin();bool good=true;
        for(int i=0;i<4;i++){
            int corner=2*c[0];for(int j=0;j<4;j++)if(j!=i){corner+=c[1<<j];int co=0;for(int m=0;m<16;m++)if((m>>i&1)&&(m>>j&1))co+=c[m];good&=d[i]+d[j]>=max(19,16+co);}good&=corner<=59;
        }if(!good)continue;++nrow;Key satellites;int t=0;for(int j=0;j<4;j++)if(j!=l)satellites[t++]=j;
        do {Key tags{},ports{};for(int j=0;j<3;j++){int q=satellites[j];tags[j]=c[(1<<l)|(1<<q)]+4*c[15^(1<<q)];Key a{};int n=0;for(int h=0;h<4;h++)if(h!=q)a[n++]=c[(1<<q)|(1<<h)]+4*c[15^(1<<h)];
            int towardlow=c[(1<<l)|(1<<q)]+4*c[15^(1<<l)];ports[j]=8*tagword(d[q],a)+towardlow;
        }rows[tags].insert(ports);}while(next_permutation(satellites.begin(),satellites.end()));
    }
    cout<<"raw permitted seven rows "<<nrow<<" marked signatures "<<rows.size()<<endl;
    int k=0;while(getline(links,line)){
        istringstream f(line);int d;f>>d;if(d!=7)continue;int id=k++;if(!admitted.count(id))continue;V K(7);for(int& r:K)f>>r;
        struct Options{Key v;vector<Key> configs;};vector<Options> choices;int support=0;
        for(int e:K){Key tags{},v{};int i=0;for(int b=e;b;b&=b-1){int a=b&-b;v[i]=countr_zero(unsigned(a));for(int z:K)if(z!=e){tags[i]+=(z&e)==a;tags[i]+=4*((z&e)==(e^a));}i++;}
            auto& o=choices.emplace_back();o.v=v;for(auto& z:rows[tags]){bool good=true;for(int j=0;j<3;j++){Ports singleton{};singleton[0]=z[j];good&=pool[sig(K,v[j])].count(singleton);}if(good)o.configs.push_back(z);}support|=e;}
        sort(choices.begin(),choices.end(),[](auto& u,auto& v){return u.configs.size()<v.configs.size();});
        array<Ports,17> state{};array<int,17> degree{},nslot{},types{};for(int j=0;j<17;j++)types[j]=sig(K,j);
        set<V> profiles;uint64_t nodes=0,hits=0;int span=popcount(unsigned(support));
        auto walk=[&](auto self,int step,int sum,int n16,int nused)->void{
            nodes++;int outside=17-span,free=span-nused,missing=1-n16;
            if(missing<0||sum+12*free+7*outside>213||sum+15*(free+outside)+missing<213)return;
            if(step==7){if(outside<missing||sum+7*outside+9*missing>213)return;++hits;V h(5);int pw=wholeWeight(K),score=pw,charge=pw,high=-1;for(int j=0;j<17;j++)if(degree[j]){
                    h[degree[j]-12]++;for(int port:state[j])if(port)charge+=vertexWeight(port/8);
                    if(degree[j]==16)high=j;else{auto ix=prices[types[j]].find(state[j]);assert(ix!=prices[types[j]].end());score+=ix->second;}}
                assert(charge>=7*222&&(charge-7*222)%6==0);int deficit=max(3,(charge-7*222)/6);deficit+=!(deficit%2);score-=6*(deficit-3);
                assert(high>=0);auto& cfg=peaks[types[high]].at(state[high]);assert(cfg.size());for(auto [i,v,w]:cfg){if(i==32){V key{id,i,v,high,span};for(int a=0;a<span;a++){key.push_back(degree[a]);for(int t:state[a])if(t)key.push_back(t);key.push_back(0);}outcome[key]=max(outcome[key],score+w);}}profiles.insert(h);return;}
            auto& row=choices[step];for(auto& z:row.configs){int add=0,add16=0,m=0,ix=0;array<Ports,3> saved{};for(;ix<3;ix++){
                int j=row.v[ix],d=z[ix]/4096;assert(d>=12&&d<=16);if(degree[j]&&degree[j]!=d)break;Ports tmp=state[j];tmp[nslot[j]]=z[ix];sort(tmp.begin(),tmp.begin()+nslot[j]+1);if(!pool[types[j]].count(tmp))break;
                if(!degree[j]){degree[j]=d;add+=d;add16+=d==16;m++;}saved[ix]=state[j];state[j]=tmp;nslot[j]++;}
                if(ix==3)self(self,step+1,sum+add,n16+add16,nused+m);
                while(ix--){int j=row.v[ix];state[j]=saved[ix];if(!--nslot[j])degree[j]=0;}
            }
        };walk(walk,0,0,0,0);cout<<"link "<<id<<" span "<<span<<" nodes "<<nodes<<" marked assignments "<<hits<<" neighbor profiles "<<profiles.size()<<endl;

    }    for(auto& [k,w]:outcome){for(int v:k)out<<v<<' ';out<<w<<'\n';}

}
