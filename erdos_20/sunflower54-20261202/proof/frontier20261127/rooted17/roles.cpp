// Enumerate physical links by the graph common to a seventeen-point and its neighbor.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using T=array<int,4>;using V=vector<int>;
int graph(vector<int> pairs){
    // A common graph has maximum degree two. Components are paths or cycles.
    V components;
    while(!pairs.empty()){
        int support=pairs.back(),edges=1;pairs.pop_back();
        bool changed=true;while(changed){changed=false;
            for(size_t i=pairs.size();i-->0;)if(pairs[i]&support){
                support|=pairs[i];pairs.erase(pairs.begin()+i);edges++;changed=true;
            }
        }
        components.push_back(2*edges+(popcount(unsigned(support))==edges));
    }
    sort(components.begin(),components.end());int signature=0;
    for(int c:components)signature=signature*16+c;
    return signature;
}
bool clique(V const& adj,unsigned pool,int target){
    if(!target)return true;
    while(popcount(pool)>=target){unsigned u=pool&-pool;pool^=u;
        if(clique(adj,pool&adj[countr_zero(u)],target-1))return true;
    }
    return false;
}
int main(int argc,char**argv){
    if(argc!=7&&argc!=8)return 2;
    bool sixtyone=argc==8&&string(argv[7])=="h61";
    bool strict=sixtyone||(argc==8&&string(argv[7])=="complete");
    int n=stoi(argv[1]),s=stoi(argv[2]);ifstream toks(argv[3]),links(argv[4]);ofstream profiles(argv[5]),roots(argv[6]);
    assert(toks&&links&&profiles&&roots);
    map<T,int> ids;V weights;T token;
    while(toks>>token[0]>>token[1]>>token[2]>>token[3]){
        int id=weights.size(),r=0,p=0;ids[token]=id;
        for(int j=1;j<4;j++){r+=token[j]/4;p+=token[j]%4;}
        weights.push_back(3*(2*token[0]-1-p-r)-r);
    }
    int nt=weights.size();string line;set<V> classes;int highCount=0;map<int,int> graphCounts;
    while(getline(links,line)){
        istringstream in(line);int d,sites=0;in>>d;V K(d);for(int &e:K){in>>e;sites|=e;}
        if(d!=17&&(d>14||d<n-(sixtyone?49:50)))continue;
        if(popcount(unsigned(sites))>=s)continue;
        V ts(d),w(d),adj(d);int energy=0;
        for(int i=0;i<d;i++){
            T t{d};int k=1;
            for(int bits=K[i];bits;bits&=bits-1){int b=bits&-bits,val=0;
                for(int j=0;j<d;j++)if(j!=i)val+=((K[j]&K[i])==b)+4*((K[j]&K[i])==(K[i]^b));
                t[k++]=val;
            }
            for(int j=0;j<d;j++)if(i!=j){
                w[i]+=popcount(unsigned(K[i]&K[j]));if(K[i]&K[j])adj[i]|=1<<j;
            }
            sort(t.begin()+1,t.end());ts[i]=ids.at(t);energy+=weights[ts[i]];
        }
        auto incident=[&](int bit){V es;for(int e:K)if(e&bit)es.push_back(e^bit);return es;};
        if(d==17){
            roots<<highCount++<<' '<<energy<<' '<<popcount(unsigned(sites));
            for(int bits=sites;bits;bits&=bits-1)roots<<' '<<graph(incident(bits&-bits));
            for(int t:ts)roots<<' '<<t;roots<<'\n';continue;
        }
        if(strict&&clique(adj,(1u<<d)-1,9))continue;
        bool noLarge= !clique(adj,(1u<<d)-1,8);
        for(int center=-1;center<32;center++){
            int bit=(center<0?0:int(1u<<center));if(bit&&!(sites&bit))continue;
            bool exterior=bit==0;
            if(exterior&&(!noLarge||d<n-49||(sixtyone&&n==56&&d<8)||popcount(unsigned(sites))>s-2))continue;
            bool ok=true;unsigned away=0;V hist;
            for(int j=0;j<d;j++){
                bool touch=bool(K[j]&bit);
                if(!touch)away|=1u<<j;
                if(w[j]>2*d+42+3*touch-(2*n-(sixtyone?58:59)))ok=false;
                hist.push_back(ts[j]+(touch?nt:0));
            }
            if(!ok||(!exterior&&clique(adj,away,9)))continue;
            int g=exterior?0:graph(incident(bit));
            sort(hist.begin(),hist.end());V key{g,d,energy};key.insert(key.end(),hist.begin(),hist.end());
            classes.insert(key);
        }
    }
    for(auto const& f:classes){for(int x:f)profiles<<x<<' ';profiles<<'\n';graphCounts[f[0]]++;}
    cout<<"distinct seventeen roots "<<highCount<<" complete marked star signatures "<<classes.size()<<" common graph types "<<graphCounts.size()<<endl;
}
