// Independently reconstruct all partial embeddings of a physical triple family with a four-site transversal.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using M=uint32_t;
vector<int> points(M mask){vector<int> v;while(mask){int j=countr_zero(mask);v.push_back(j);mask &= mask-1;}return v;}
int main(int argc,char**argv){
 vector<M> requested;for(int i=1;i<argc;i++)requested.push_back(stoul(argv[i]));sort(requested.begin(),requested.end());M named=0;for(M r:requested)named|=r;int a=popcount(named);
 if(named!=(1u<<a)-1)return 3;map<vector<M>,vector<vector<int>>> mapcache;int count=0,d;set<vector<int>> all;
 while(cin>>d){vector<M> fam(d);M U=0;for(M&r:fam){cin>>r;U|=r;}count++;
  for(int p:points(U)){
   vector<M> shared,unrooted;M near=0;
   for(M r:fam){if(r>>p&1){M s=r^(1u<<p);shared.push_back(s);near|=s;}else unrooted.push_back(r);}
   if(shared.size()!=requested.size()||popcount(near)!=a)continue;
   vector<int> idx=points(near);auto label=[&](M t){M s=0;for(int i=0;i<a;i++)if(t>>idx[i]&1)s|=1u<<i;return s;};
   for(M&s:shared)s=label(s);sort(shared.begin(),shared.end());auto pos=mapcache.find(shared);
   if(pos==mapcache.end()){vector<vector<int>> G;vector<int> v(a);iota(v.begin(),v.end(),0);
    do{vector<M> pull;for(M e:requested){M t=0;for(int i=0;i<a;i++)if(e>>v[i]&1)t|=1u<<i;pull.push_back(t);}sort(pull.begin(),pull.end());if(pull==shared)G.push_back(v);}while(next_permutation(v.begin(),v.end()));pos=mapcache.emplace(shared,G).first;}
   if(pos->second.empty())continue;vector<int> sites=points(U&~near&~(1u<<p));vector<vector<M>> images;
   for(auto&g:pos->second){
     vector<M> out;for(M r:unrooted){M f=0;for(int i=0;i<a;i++)if(r>>idx[i]&1)f|=1u<<g[i];out.push_back(f);}images.push_back(out);
   }
   auto extend=[&](auto&&self,int at,M marked,int k)->void{
     if(all_of(unrooted.begin(),unrooted.end(),[&](M t){return (t&marked)!=0;})){
      vector<int> overlap;for(M t:unrooted)overlap.push_back(64*popcount(t&marked));
      for(auto&im:images){auto encoded=overlap;for(int j=0;j<(int)im.size();j++)encoded[j]+=im[j];sort(encoded.begin(),encoded.end());all.insert(encoded);}
     }
     if(k==4)return;
     for(int j=at;j<(int)sites.size();j++)self(self,j+1,marked|(1u<<sites[j]),k+1);
   };extend(extend,0,0,0);
  }
 }
 for(auto&r:all){cout<<r.size();for(int n:r)cout<<' '<<n;cout<<'\n';}
 cerr<<"independent physical catalogue types "<<count<<" distinct legal projections "<<all.size()<<'\n';
}
