#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <set>
#include <vector>
using namespace std;constexpr int V=17;
int pop(int a){return popcount(unsigned(a));}
vector<int> verts(int a){vector<int>v;for(;a;a&=a-1)v.push_back(countr_zero(unsigned(a)));return v;}
struct Template{int d,span;vector<int> f,roles,orbit;};
vector<Template> all;
vector<int> representatives(Template& h){
    h.orbit.resize(h.span);
    int n=h.span,deg[V]={},pairs[V][V]={};vector<bool> literal(1<<n);
    for(int t:h.f){
        literal[t]=true;auto pts=verts(t);
        for(int a:pts){deg[a]++;for(int b:pts)pairs[a][b]++;}
    }
    auto same=[&](int a,int b){
        if(deg[a]!=deg[b])return false;
        vector<int> dom(n,-1);dom[a]=b;
        auto rec=[&](auto&& self,int remaining,int free)->bool{
            if(!remaining)return true;
            int u=-1,chosen=0,size=n+1;
            for(int i:verts(remaining)){
                int allowed=0;
                for(int j:verts(free)){
                    if(deg[i]!=deg[j])continue;
                    bool ok=true;for(int k=0;k<n;k++)if(dom[k]>=0&&pairs[i][k]!=pairs[j][dom[k]])ok=false;
                    if(ok)allowed|=1<<j;
                }
                int count=pop(allowed);if(count<size){size=count;u=i;chosen=allowed;}
            }
            for(int j:verts(chosen)){
                bool ok=true;for(int t=0;t<n;t++)if(dom[t]>=0)
                    for(int k=0;k<t;k++)if(dom[k]>=0&&literal[(1<<u)|(1<<t)|(1<<k)]!=literal[(1<<j)|(1<<dom[t])|(1<<dom[k])])ok=false;
                if(ok){dom[u]=j;if(self(self,remaining^(1<<u),free^(1<<j)))return true;dom[u]=-1;}
            }
            return false;
        };
        return rec(rec,((1<<n)-1)^(1<<a),((1<<n)-1)^(1<<b));
    };
    vector<int> reps;
    for(int i=0;i<n;i++){
        bool fresh=true;for(int r:reps)if(same(i,r)){fresh=false;h.orbit[i]=r;break;}
        if(fresh){reps.push_back(i);h.orbit[i]=i;}
    }
    return reps;
}

int main(int argc,char**argv){ifstream f(argv[1]);assert(f);vector<int> roots;
 for(string l;getline(f,l);){istringstream in(l);Template h;in>>h.d;int m=0,v;while(in>>v){h.f.push_back(v);m|=v;}h.span=bit_width(unsigned(m));if(h.d>=12&&h.d<=15&&h.span<17)h.roles=representatives(h);if(h.d==15)roots.push_back(all.size());all.push_back(move(h));}
 int nr=0,nrecords=0;for(int i=0;i<67;i++){ifstream in(string(argv[2])+"/marked_domains17_"+to_string(i)+".txt");if(!in)continue;
    vector<vector<unsigned>> A(V,vector<unsigned>(all.size()));string term;int count=0;
    for(string line;getline(in,line);){istringstream s(line);string t;s>>t;if(t=="complete"||t=="excluded"){term=t;int j;s>>j;assert(i==j);continue;}int a=stoi(t),h,u;s>>h>>u;A[a][h]|=1u<<u;count++;}
    if(term.empty())continue;if(term=="excluded"){assert(!count);nr++;continue;}
    auto& root=all.at(roots.at(i));for(int a=0;a<root.span;a++)for(int j=0;j<int(all.size());j++){
       unsigned x=A[a][j];assert(x==A[root.orbit[a]][j]);if(!x)continue;auto& h=all[j];assert(11<h.d&&h.d<15);
       for(int u=0;u<h.span;u++)assert(((x>>u)&1u)==((x>>h.orbit[u])&1u));}
    nr++;nrecords+=count;
 }cout<<"physical tables checked "<<nr<<" paired roles "<<nrecords<<" all source and target orbit tests passed"<<endl;if(argc==4)assert(nr==67);
}
