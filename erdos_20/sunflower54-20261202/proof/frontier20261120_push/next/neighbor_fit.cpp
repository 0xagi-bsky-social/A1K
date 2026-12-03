// Integer assignment upper bounds for simultaneous scores around a complete site star.
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
constexpr int miss=-1000000;
struct Value {int d,span,role,w,b;};
struct Center {int d,w;vector<int> role;};
int assign(const vector<vector<int>>& reward){
    int n=reward.size(),m=reward[0].size();if(n>m)return miss;
    vector<int> u(n+1),v(m+1),p(m+1),way(m+1);
    for(int i=1;i<=n;i++){
        p[0]=i;int j0=0;vector<int> mins(m+1,INT_MAX/2);vector<bool> used(m+1);
        do{
            used[j0]=true;int i0=p[j0],delta=INT_MAX,j1=-1;
            for(int j=1;j<=m;j++)if(!used[j]){
                int current=-reward[i0-1][j-1]-u[i0]-v[j];
                if(current<mins[j]){mins[j]=current;way[j]=j0;}
                if(mins[j]<delta){delta=mins[j];j1=j;}
            }
            for(int j=0;j<=m;j++){
                if(used[j]){u[p[j]]+=delta;v[j]-=delta;}else mins[j]-=delta;
            }
            j0=j1;
        }while(p[j0]);
        do{int j1=way[j0];p[j0]=p[j1];j0=j1;}while(j0);
    }
    int dual=0,primal=0;
    for(int i=1;i<=n;i++)dual-=u[i];
    for(int j=1;j<=m;j++){
        assert(v[j]<=0);dual-=v[j];
        if(p[j])primal+=reward[p[j]-1][j-1];
        for(int i=1;i<=n;i++)assert(u[i]+v[j]<=-reward[i-1][j-1]);
    }
    assert(dual==primal);return dual;
}
using Price=array<int,2>;
const vector<Price> prices{{0,1},{1,1},{1,2},{1,4},{1,8},{1,16},{2,1},{4,1},{8,1},{16,1},{1,32},{1,64},{1,128},{32,1}};
int main(int argc,char**argv){
    if(argc!=5 && argc!=6)return 2;
    int N=stoi(argv[1]),cap=stoi(argv[2]),D=stoi(argv[3]);
    int maxEdges=argc==6 ? stoi(argv[5]) : N*D/2;
    if(maxEdges<0 || maxEdges>N*D/2)return 4;
    ifstream fs("neighbor_centers.txt"),vs("neighbor_values.txt"),in(argv[4]);if(!fs||!vs||!in)return 3;
    vector<Value> vals;Value x;int nr=0;while(vs>>x.d>>x.span>>x.role>>x.w>>x.b){vals.push_back(x);nr=max(nr,x.role+1);}
    vector<vector<Center>> templates(cap+1);string line;
    while(getline(fs,line)){istringstream is(line);Center h;int k;is>>h.d>>h.w;while(is>>k)h.role.push_back(k);if(h.d<=cap)templates[h.d].push_back(h);}
    using Grid=vector<vector<int>>;
    map<pair<int,int>,vector<Grid>> cache;map<pair<int,int>,vector<int>> upper_cache;
    int idx;while(getline(in,line)){
        istringstream is(line);is>>idx;vector<int> ns(cap+1);
        int v=0;for(auto& n:ns){is>>n;v+=n;}
        auto key=make_pair(v,cap);
        if(!cache.count(key)){
            vector<int> U(cap+1);for(auto x:vals)if(x.d<=cap&&x.span<v)U[x.d]=max(U[x.d],x.w);
            vector<Grid> grids;
            for(auto [a,b]:prices){
                Grid g(nr,vector<int>(cap+1,miss));
                for(auto x:vals)if(x.d<=cap&&x.span<v)g[x.role][x.d]=max(g[x.role][x.d],a*(x.w-U[x.d])+b*x.b);
                grids.push_back(g);
            }
            cache[key]=grids;upper_cache[key]=U;
        }
        auto& U=upper_cache[key];auto& grids=cache[key];
        int coverage=0,initial=0;for(int d=1;d<=cap;d++)initial+=ns[d]*U[d];
        int required=6*N*(N+1)-12*maxEdges;int score=3*(2*(N-D)+2);
        vector<int> order;for(int d=1;d<=cap;d++)if(ns[d])order.push_back(d);
        sort(order.begin(),order.end(),[&](int a,int b){return templates[a].size()<templates[b].size();});
        for(int d:order){
            vector<int> other;for(int g=1;g<=cap;g++)other.insert(other.end(),ns[g]-(g==d),g);
            bool feasible=false;
            for(auto &h:templates[d]){
                if(h.role.size()>other.size()||initial-U[d]+h.w<required)continue;
                bool allow=true;
                for(int z=0;z<int(prices.size())&&allow;z++){
                    auto [a,b]=prices[z];int need=a*(required-initial+U[d]-h.w)+b*(score*d-h.w);
                    auto& g=grids[z];Grid r;int cheap=0;
                    for(int role:h.role){
                        vector<int> q;for(int e:other)q.push_back(g[role][e]);
                        cheap+=*max_element(q.begin(),q.end());r.push_back(move(q));
                    }
                    if(cheap<need||assign(r)<need)allow=false;
                }
                if(allow){feasible=true;break;}
            }
            if(!feasible){coverage=d;break;}
        }
        cout<<idx<<' '<<coverage<<'\n';if(idx%32==0)cout.flush();
    }
}
