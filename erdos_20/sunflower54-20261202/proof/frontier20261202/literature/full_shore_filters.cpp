// Price possible 20-row neighborhoods at a maximum-degree point of maximum tied weight.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;using Mask=unsigned;
struct Root{int id;vector<Mask> triples;array<int,13> sig;int weight;};
int main(int argc,char**argv){
    assert(argc==3);ifstream f(argv[1]);assert(f);int top=stoi(argv[2]);string l;
    vector<int> seen(21);vector<Root> roots;map<vector<int>,int> code;
    vector<array<int,12>> prices;
    while(getline(f,l)){
        istringstream z(l);int d;z>>d;int id=seen[d]++;if(d>top)continue;
        vector<Mask> K;Mask row,support=0;while(z>>row){support|=row;K.push_back(row);}
        if(bit_width(support)>13)continue;
        int w=3*d*d;
        for(int j=0;j<d;j++)for(int i=0;i<j;i++)
            w+=6*int(!(K[i]&K[j]))-2*int(popcount(K[i]&K[j])==2);
        array<int,13> marked;
        for(int i=0;i<13;i++){
            vector<Mask> edges;Mask point=1u<<i;
            for(auto k:K)if(k&point)edges.push_back(k^point);
            vector<int> components;while(!edges.empty()){
                Mask c=edges.back();edges.pop_back();int e=1;
                for(;;){
                    auto it=find_if(edges.begin(),edges.end(),[&](auto edge){return bool(edge&c);});
                    if(it==edges.end())break;
                    ++e;c|=*it;edges.erase(it);
                }
                components.push_back(e*16+popcount(c));
            }
            sort(components.begin(),components.end());
            auto [it,created]=code.emplace(components,code.size());
            if(created){array<int,12> init;init.fill(-10000);prices.push_back(init);}
            int si=it->second;marked[i]=si;prices[si][d]=max(prices[si][d],w);
            if(components.empty())prices[si][0]=0;
        }
        if(d==top){sort(marked.begin(),marked.end());roots.push_back({id,move(K),marked,w});}
    }
    string prefix=string(argv[1]);map<pair<array<int,13>,int>,int> cache;
    int excluded=0,retained=0;
    for(auto const& k:roots){
        auto key=pair{k.sig,k.weight};auto it=cache.find(key);int upper;
        if(it==cache.end()){
            array<int,81> sums;sums.fill(-10000);sums[0]=0;
            for(int si:k.sig){
                array<int,81> next;next.fill(-10000);
                for(int n=0;n<=80-top;n++)if(sums[n]>=0)
                    for(int d=0;d<=top&&n+d<=80-top;d++)if(prices[si][d]>=0)
                        next[n+d]=max(next[n+d],sums[n]+(d==top?min(prices[si][d],k.weight):prices[si][d]));
                sums=next;
            }
            upper=sums[80-top]+k.weight;cache[key]=upper;
        }else upper=it->second;
        if(upper<2520){++excluded;continue;}
        ++retained;cout<<k.id<<'\n';
    }
    cerr<<"degree "<<top<<" roots "<<roots.size()<<" priced out "<<excluded<<" open "<<retained<<" distinct programs "<<cache.size()<<endl;
}
