// Physical triple links at a core site with a distinguished p-neighbor and four external covering labels.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;using U=uint32_t;
vector<int> bits(U t){vector<int> v;for(;t;t&=t-1)v.push_back(countr_zero(t));return v;}
int main(int argc,char**argv){
 if(argc<2)return 2;vector<U> model;for(int i=1;i<argc;i++)model.push_back(stoul(argv[i]));sort(model.begin(),model.end());U sup=0;for(U v:model)sup|=v;int n=popcount(sup);if(sup+1!=(1u<<n))return 3;
 map<vector<U>,vector<vector<int>>> maps;set<vector<int>> patterns;int d;long long roles=0,placements=0;
 while(cin>>d){vector<U> family(d);U all=0;for(U&r:family){cin>>r;all|=r;}
  for(int p:bits(all)){
   vector<U> edges,other;U names=0;for(U x:family)if(x>>p&1){x^=1u<<p;edges.push_back(x);names|=x;}else other.push_back(x);
   if(edges.size()!=model.size()||popcount(names)!=n)continue;
   if(any_of(other.begin(),other.end(),[&](U r){return (r&~names)==0;}))continue;
   auto original=bits(names);auto local=[&](U mask){U s=0;for(int i=0;i<n;i++)if(mask>>original[i]&1)s|=1u<<i;return s;};
   vector<U> norm;for(auto x:edges)norm.push_back(local(x));sort(norm.begin(),norm.end());
   if(!maps.count(norm)){vector<int> q(n);iota(q.begin(),q.end(),0);auto&bucket=maps[norm];do{vector<U> rep;for(U x:norm){U h=0;for(int i:bits(x))h|=1u<<q[i];rep.push_back(h);}sort(rep.begin(),rep.end());if(rep==model)bucket.push_back(q);}while(next_permutation(q.begin(),q.end()));}
   auto&mp=maps[norm];if(mp.empty())continue;roles++;U free=all&~names&~(1u<<p);
   for(U h=free;;h=(h-1)&free){if(popcount(h)<=4&&all_of(other.begin(),other.end(),[&](U x){return x&h;})){
     placements++;for(auto&v:mp){vector<int> codes;for(U x:other){U z=0;for(int i=0;i<n;i++)if(x>>original[i]&1)z|=1u<<v[i];codes.push_back((popcount(x&h)<<6)+z);}sort(codes.begin(),codes.end());patterns.insert(codes);}
    }if(!h)break;}
  }
 }
 for(auto&z:patterns){cout<<z.size();for(int x:z)cout<<' '<<x;cout<<'\n';}
 cerr<<"rooted link placements "<<roles<<' '<<placements<<" distinct projected histograms "<<patterns.size()<<'\n';
}
