// Maximum ambient degree compatible with a marked shore-link fingerprint.
// Equality of fingerprints is only a necessary condition, so collisions are harmless.
#include <algorithm>
#include <array>
#include <bit>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;using Mask=unsigned;
vector<int> invariant(const vector<Mask>&g){
 array<int,17> degree{};for(Mask a:g)for(Mask z=a;z;z&=z-1)degree[countr_zero(z)]++;
 vector<int> sig;for(Mask a:g){
  array<int,3> ds{};int i=0;for(Mask z=a;z;z&=z-1)ds[i++]=degree[countr_zero(z)];
  sort(ds.begin(),ds.end());int d0=0,d2=0;for(Mask b:g){int k=popcount(a&b);d0+=k==0;d2+=k==2;}
  sig.push_back((((16*ds[0]+ds[1])*16+ds[2])*16+d0)*16+d2);
 }
 sort(sig.begin(),sig.end());return sig;
}
int main(int argc,char**argv){
 auto root=filesystem::absolute(argv[1]);int low=stoi(argv[2]);if(low<6||low>12)return 3;
 map<vector<int>,int> caps;vector<pair<int,vector<int>>> klass;vector<Mask> ext;
 for(Mask x=0;x<(1u<<17);x++)if(popcount(x)==4)ext.push_back(x);
 for(int d=low;d<=(low>=9?15:16);d++){ifstream in(d<10?root/("all_low_"+to_string(d)+".txt"):root.parent_path()/"stars"/("eligible_"+to_string(d)+".txt"));if(!in)return 2;
  string l;int m=-1;while(getline(in,l)){m++;stringstream ss(l);Mask z;vector<Mask> f;while(ss>>z)f.push_back(z);
   int span=bit_width(*max_element(f.begin(),f.end()));if(span>17)continue;
   if(d==low){if(span>13)continue;if(d==9&&all_of(f.begin(),f.end(),[&](Mask a){return all_of(f.begin(),f.end(),[&](Mask b){return bool(a&b);});}))continue;
    auto id=invariant(f);klass.emplace_back(m,id);caps[id]=d;continue;}
   // Every large splitting ambient link has at most eight incidences on this shore.
   const bool split=any_of(f.begin(),f.end(),[&](Mask a){return count_if(f.begin(),f.end(),[&](Mask b){return !(a&b);})==8;});
   if((d==15&&low>=9&&split)||(low<9&&d>=15&&!split))continue;
   if(d==9&&all_of(f.begin(),f.end(),[&](Mask a){return all_of(f.begin(),f.end(),[&](Mask b){return bool(a&b);});}))continue;
   set<Mask> seen;
   for(Mask r:ext){
    Mask outside=r>>span;if(outside!=(1u<<popcount(outside))-1)continue;
    Mask t=0;for(int i=0;i<d;i++)if(!(f[i]&r))t|=1u<<i;
    if(popcount(t)!=low||!seen.insert(t).second)continue;
    vector<Mask> sh;for(Mask a=t;a;a&=a-1)sh.push_back(f[countr_zero(a)]);
    auto id=invariant(sh);auto it=caps.find(id);if(it!=caps.end())it->second=max(it->second,d);
   }
  }
 }
 map<int,int> freq;
 for(auto &[m,id]:klass){int d=caps.at(id);freq[d]++;cout<<m<<' '<<d<<'\n';}
 for(auto [d,c]:freq)cerr<<low<<" maximum ambient degree "<<d<<" classes "<<c<<'\n';
}
