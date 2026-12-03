#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <vector>
using namespace std;using Mask=unsigned;
bool sf(Mask a,Mask b,Mask c){return (a&b)==(a&c)&&(a&b)==(b&c);}
int main(int argc,char**argv){
 if(argc<4)return 2;ifstream in(argv[1]);int k=stoi(argv[2]),h=stoi(argv[3]),id=-1;string line;
 while(getline(in,line)){
  id++;stringstream ss(line);Mask a;vector<Mask>F;while(ss>>a)F.push_back(a);if(F.size()!=size_t(k))return 3;
  int n=bit_width(*max_element(F.begin(),F.end()));
  int maxsites=h==20 ? 16 : 26; if(n+1>maxsites)continue;
  vector<Mask> small,full,chosen,pairs;
  auto transversal=[&](Mask t){return all_of(F.begin(),F.end(),[&](Mask z){return bool(z&t);});};
  for(Mask b=0;b<(1u<<n);b++){
   if(popcount(b)==2&&transversal(b))pairs.push_back(b);
   if(popcount(b)==3&&transversal(b))small.push_back(b);
   if(popcount(b)==4&&transversal(b))full.push_back(b);
  }
  // Nonempty two-transversal kernels require a separate two-fresh branch.
  if(!pairs.empty())continue;
  for(Mask &z:F)z|=1u<<n;
  auto accepts=[&](Mask x){
   if(bit_width(x)>unsigned(maxsites))return false;
   for(Mask t=x;t;t&=t-1){Mask bit=t&-t;int d=0;for(Mask y:F)d+=!!(y&bit);for(Mask y:chosen)d+=!!(y&bit);if(d>=k)return false;}
   for(Mask y:chosen){
    if(!(x&y))return false;
    for(Mask a:F)if(sf(a,x,y))return false;
   }
   for(int i=0;i<int(chosen.size());i++)for(int j=0;j<i;j++)if(sf(x,chosen[i],chosen[j]))return false;
   return true;
  };
  auto named=[&](auto&& self,int pos)->void{
   int need=h-k-int(chosen.size());
   if(need==0){cout<<id<<' '<<n;for(Mask x:chosen)cout<<' '<<x;cout<<'\n';return;}
   for(int i=pos;i+need<=int(full.size());i++){
    Mask x=full[i];if(!accepts(x))continue;
    chosen.push_back(x);self(self,i+1);chosen.pop_back();
   }
  };
  // Each word outside the support of F has exactly one fresh label and one
  // three-point transversal. Equal fresh labels are permitted across the
  // different transversals. A triple occurs in at most two four-sets.
  auto extra=[&](auto&& self,int slot,int used)->void{
   if(slot==int(small.size())||int(chosen.size())==h-k){named(named,0);return;}
   Mask s=small[slot];int old=count_if(F.begin(),F.end(),[&](Mask a){return (a&s)==s;});
   self(self,slot+1,used);
   for(int v=0;v<=used&&old<2;v++){
    Mask x=s|(1u<<(n+1+v));if(!accepts(x))continue;
    chosen.push_back(x);int u=max(used,v+1);self(self,slot+1,u);
    for(int w=v+1;w<=u&&old==0&&int(chosen.size())<h-k;w++){
     Mask y=s|(1u<<(n+1+w));if(!accepts(y))continue;
     chosen.push_back(y);self(self,slot+1,max(u,w+1));chosen.pop_back();
    }
    chosen.pop_back();
   }
  };
  extra(extra,0,0);
 }
}
