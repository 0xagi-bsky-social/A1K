// Realize each ordinary link on the graph of rows jointly containing it and p.
// Preserve the score and four literal cells at every such row.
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
#include <vector>
using namespace std;
using V=vector<int>;
using U=uint64_t;

struct Anchor {int from,to,edge;};
struct Marking {V graph;vector<vector<Anchor>> frames;};
map<V,pair<V,vector<V>>> frameCache;
Marking mark(const V& rows,int site,bool all){
    V raw,ids,vertices;
    int mask=0;
    for(int i=0;i<int(rows.size());i++)if(rows[i]>>site&1){
        raw.push_back(rows[i]^(1<<site));ids.push_back(i);mask|=raw.back();
    }
    for(int x=mask;x;x&=x-1)vertices.push_back(countr_zero(unsigned(x)));
    V compact;
    for(int r:raw){int x=0;for(int j=0;j<int(vertices.size());++j)
        x|=((r>>vertices[j])&1)<<j;compact.push_back(x);}
    auto sorted=compact;sort(sorted.begin(),sorted.end());
    auto it=frameCache.find(sorted);
    if(it==frameCache.end()){
        V order(vertices.size());for(int j=0;j<int(order.size());++j)order[j]=j;
        V best;vector<V> frames;
        do{V now;for(int r:compact){int value=0;for(int j=0;j<int(order.size());++j)
            value|=((r>>j)&1)<<order[j];now.push_back(value);}
            sort(now.begin(),now.end());
            if(frames.empty()||now<best){best=now;frames.clear();}
            if(now==best)frames.push_back(order);
        }while(next_permutation(order.begin(),order.end()));
        it=frameCache.emplace(sorted,make_pair(best,frames)).first;
    }
    Marking out;out.graph=it->second.first;
    for(auto const& perm:it->second.second){
        vector<Anchor> mapping(compact.size());
        for(int j=0;j<int(compact.size());++j){
            int z=compact[j],x=countr_zero(unsigned(z)),y=bit_width(unsigned(z))-1;
            if(perm[x]>perm[y])swap(x,y);
            int pos=(1<<perm[x])|(1<<perm[y]);
            int k=lower_bound(out.graph.begin(),out.graph.end(),pos)-out.graph.begin();
            assert(out.graph.at(k)==pos);
            mapping[k]={vertices[x],vertices[y],ids[j]};
        }
        out.frames.push_back(move(mapping));if(!all)break;
    }return out;
}
int B(const V& rows,int e){
    int s=3*rows.size();
    for(int r:rows)s+=((r&e)==0?3:popcount(unsigned(r&e))==2?-1:0);
    return s;
}
int main(int argc,char**argv){
    assert(argc==5);
    ifstream input(argv[1]),dom(argv[2]),source(argv[3]);
    string prefix=argv[4];assert(input&&dom&&source);
    map<V,int> domains;int d,allowed;while(dom>>d>>allowed){
        V rows(d);for(int& t:rows)dom>>t;assert(domains.emplace(rows,allowed).second);
    }
    map<U,int> g;U key;while(source>>key){int limit;source>>limit;g[key]=limit;for(int j=0;j<10;j++){int v;source>>v;}}
    map<V,set<V>> bank;vector<V> roots;string line;
    while(getline(input,line)){
        istringstream s(line);s>>d;if(d<6||d>16)continue;
        V rows(d);int span=0;for(int&r:rows){s>>r;span|=r;}
        if(d==16){roots.push_back(rows);continue;}
        span=bit_width(unsigned(span));if(span>17)continue;
        V sorted=rows;sort(sorted.begin(),sorted.end());allowed=domains.at(sorted);
        V weights;int w=0;for(int e:rows){weights.push_back(B(rows,e));w+=weights.back();}
        for(int p=0;p<min(17,span+1);++p)if(allowed>>p&1){
            auto m=mark(rows,p,true);
            for(auto const& frame:m.frames){V record{d,w};
                for(auto [x,y,e]:frame){
                    array<int,4> counts{};
                    for(int f:rows)if(!(f>>p&1))++counts[((f>>x)&1)+2*((f>>y)&1)];
                    int packed=0;for(int c:counts)packed=32*packed+c;
                    record.push_back(packed);record.push_back(weights[e]);
                }
                bank[m.graph].insert(move(record));
            }
        }
    }
    assert(roots.size()==37);
    for(int i=0;i<37;i++){
        ofstream out(prefix+to_string(i)+".txt");assert(out);auto const& rows=roots[i];int total=0;
        for(int q=0;q<17;q++){
            auto m=mark(rows,q,false);auto const& frame=m.frames.at(0);
            V tag;for(auto [x,y,e]:frame){
                int word=0;for(int v:{q,x,y}){
                    int digit=0;for(int h:rows)if(h!=rows[e]){
                        digit+=((h&rows[e])==(1<<v))+4*((h&rows[e])==(rows[e]^(1<<v)));
                    }
                    word=word*8+digit;
                }tag.push_back(word);
            }
            set<V> profiles;
            for(auto const& r:bank[m.graph]){
                bool ok=true;V prof{r[0],r[1]};
                for(int j=0;j<int(frame.size());++j){
                    U k=U(tag[j])*(1<<20)+r[2+2*j];
                    auto it=g.find(k);if(it==g.end()){ok=false;break;}
                    prof.push_back(r[3+2*j]);prof.push_back(20-it->second);
                    prof.push_back(r[2+2*j]);
                }
                if(ok)profiles.insert(move(prof));
            }
            // At unmarked empty neighbors only the largest weight at each degree is needed.
            map<int,int> maxima;
            if(frame.empty()){
                for(auto const& p:profiles)maxima[p[0]]=max(maxima[p[0]],p[1]);
                profiles.clear();for(auto [d,w]:maxima)profiles.insert({d,w});
            }
            out<<q<<' '<<frame.size();
            for(auto a:frame)out<<' '<<a.edge<<' '<<a.from<<' '<<a.to;
            out<<' '<<profiles.size()<<'\n';
            for(auto& r:profiles){for(int z:r)out<<z<<' ';out<<'\n';}
            total+=profiles.size();
        }
        cout<<"root "<<i<<" marked profiles "<<total<<endl;
    }
}
