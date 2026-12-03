// Independent destructive-branch test: reject every purportedly impossible extra mate size.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using V=vector<int>;
bool is_sf(int a,int b,int c){int code=a&b;return (c&(a|b))==code;}
struct Test{
    vector<V> adj;V ext;long long nodes=0;bool budget=false;
    bool choose(V live,V& stack,int n){
        ++nodes;if(nodes>100000){budget=true;return true;}
        if(!n)return true;
        while(int(live.size())>=n){
            vector<V> colors;
            for(int t:live){auto it=colors.begin();for(;it!=colors.end();++it)if(none_of(it->begin(),it->end(),[&](int j){return bool(adj[t][j]);}))break;
                if(it==colors.end())colors.push_back({t});else it->push_back(t);}
            if(int(colors.size())<n)return false;
            int t=colors.back().back();live.erase(find(live.begin(),live.end(),t));V next;
            for(int v:live)if(adj[t][v]&&none_of(stack.begin(),stack.end(),[&](int a){return is_sf(ext[a],ext[t],ext[v]);}))next.push_back(v);
            stack.push_back(t);if(choose(next,stack,n-1))return true;stack.pop_back();
        }
        return false;
    }
};
int main(int argc,char**argv){
    assert(argc>3);ifstream raw(argv[1]);string prefix=argv[2],l;vector<V> roots;
    while(getline(raw,l)){istringstream is(l);int d;is>>d;if(d!=16)continue;V a(d);for(int&x:a)is>>x;roots.push_back(a);}
    for(int ix=3;ix<argc;ix++){
        int id=stoi(argv[ix]);auto K=roots.at(id);int used=0;for(int r:K)used|=r;
        ifstream f(prefix+to_string(id)+".txt");assert(f);map<int,pair<int,int>> bound;
        int s,k,u;while(f>>s>>k>>u){assert(popcount(unsigned(s))==4&&0<s&&s<(1<<17));assert(bound.emplace(s,make_pair(k,u)).second);}
        assert(bound.size()==2380);map<pair<int,int>,long long> settled;long long tested=0,calls=0;
        for(auto const& [s,p]:bound){
            auto [k,u]=p;V fixed;for(int r:K)if(!(r&s))fixed.push_back(r);
            assert(k==int(fixed.size())&&k<=u&&u<=20);
            if(u==(k>=12?18:20))continue;
            int mask=s&used,extras=popcount(unsigned(s^mask));auto tag=make_pair(mask,extras);
            if(settled.count(tag)){assert(settled[tag]==u);continue;}
            Test t;for(auto const& [v,b]:bound)if(!(s&v)&&all_of(fixed.begin(),fixed.end(),[&](int r){return (r&v)!=0;}))t.ext.push_back(v);
            int n=t.ext.size();t.adj.assign(n,V(n));V sites(n),stack; iota(sites.begin(),sites.end(),0);
            for(int j=0;j<n;j++)for(int l=0;l<j;l++)
                if((t.ext[j]&t.ext[l])&&none_of(K.begin(),K.end(),[&](int r){return is_sf(r,t.ext[j],t.ext[l]);}))
                    t.adj[j][l]=t.adj[l][j]=1;
            vector<int> d(n);for(int j=0;j<n;j++)d[j]=accumulate(t.adj[j].begin(),t.adj[j].end(),0);
            sort(sites.begin(),sites.end(),[&](int a,int b){return d[a]>d[b];});
            bool can=t.choose(sites,stack,u-k+1);
            if(can){cerr<<id<<" cannot certify "<<s<<" size "<<u<<" nodes "<<t.nodes<<" budget "<<t.budget<<endl;return 3;}
            calls+=t.nodes;++tested;settled[tag]=u;
        }
        cout<<id<<" exterior rows "<<bound.size()<<" independently excluded distinct improvements "<<tested<<" DFS nodes "<<calls<<endl;
    }
}
