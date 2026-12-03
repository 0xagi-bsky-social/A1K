// Necessary signatures of a twenty-neighbor row against a complete large split star.
#include <algorithm>
#include <array>
#include <memory>
#include <set>
#include "shore_environment.hpp"
#include <bit>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <map>
#include <vector>
using namespace std;
using Mask=unsigned;
bool flower(Mask a,Mask b,Mask c){return (a&b)==(b&c)&&(b&c)==(a&c);}
int main(int argc,char**argv){
 filesystem::path root=filesystem::absolute(argv[1]).lexically_normal();if(root.filename()==".")root=root.parent_path();int floor=stoi(argv[2]);
 vector<Mask> exterior,aux;
 for(Mask m=0;m<(1u<<17);m++)if(popcount(m)==4)exterior.push_back(m);
 const bool all=argc>3 && string(argv[3])=="all";
 const bool reduced=argc>5;const bool global=reduced&&string(argv[5])=="all_exact";const bool strong=global||(reduced&&string(argv[5])=="exact");set<tuple<int,int,Mask>> allowed_roots;
 if(reduced&&!global){ifstream roots(root/"shore_roots.txt");int d,m,k;Mask r;while(roots>>d>>m>>r>>k)if(k>=floor)allowed_roots.emplace(d,m,r);if(allowed_roots.empty())return 4;}
 const bool dump=argc>4;ofstream dumpfile;if(dump)dumpfile.open(argv[4]);
 for(int d=all?floor:15;d<=16;d++){
  int model=-1;ifstream fin(root.parent_path()/"stars"/("eligible_"+to_string(d)+".txt"));string line;if(!fin){cerr<<"missing full point links"<<endl;return 2;}
  while(getline(fin,line)){
   model++;stringstream ss(line);vector<Mask> f;Mask z;while(ss>>z)f.push_back(z);
   bool large=false;for(Mask x:f){int k=count_if(f.begin(),f.end(),[&](Mask y){return !(x&y);});if(k==8)large=true;}
   if(!large && !all)continue;
   if(d==16&&!large)continue;
   vector<Mask> miss;
   for(Mask r:exterior){unsigned m=0;for(int i=0;i<d;i++)if(!(r&f[i]))m|=1u<<i;miss.push_back(m);}
   map<int,array<int,3>>out;int top=-1;Mask witness=0;
   for(size_t x=0;x<exterior.size();x++){
    int k=popcount(miss[x]);if(k<floor||(strong&&k!=floor)||(reduced&&!global&&!allowed_roots.count({d,model,exterior[x]})))continue;
    if(global){
      int span=bit_width(*max_element(f.begin(),f.end()));
      Mask outside=exterior[x]>>span;
      if(outside!=(1u<<popcount(outside))-1)continue;
    }
    unique_ptr<ShoreEnvironment> env;if(reduced)env=make_unique<ShoreEnvironment>(exterior,f,exterior[x]);
    auto &h=out[k];h[0]++;
    const int need=20-k;
    vector<Mask> pool;
    for(size_t j=0;j<exterior.size();j++)if(!(exterior[x]&exterior[j])&&!(miss[x]&miss[j]))pool.push_back(exterior[j]);
    vector<int> label;
    vector<vector<char>> compatible;
    if(strong){
     label.resize(1u<<17);for(size_t i=0;i<pool.size();i++)label[pool[i]]=i;
     compatible.assign(pool.size(),vector<char>(pool.size()));
     for(size_t i=0;i<pool.size();i++)for(size_t j=i+1;j<pool.size();j++){
      Mask v=pool[i],w=pool[j];bool ok=(v&w)!=0;
      if(ok)for(Mask a:f)if(flower(v,w,a)){ok=false;break;}
      compatible[i][j]=ok;
     }
    }
    int nodes=0;bool found=false;vector<Mask>chosen;
    // Branch exhaustively, detecting success or an explicit resource-open.
    auto extend=[&](auto&& self,const vector<Mask>& ps)->bool{
     if(chosen.size()==(size_t)need){
      // A maximum independent shore can replace none of the nonshore central
      // rows for free. Hall matching is equivalent by bipartite vertex cover.
      vector<int> owner(chosen.size(),-1);
      auto match=[&](auto&& go,int i,Mask &seen)->bool{
       for(int j=0;j<int(chosen.size());j++)if(!(seen&(1u<<j))&&!(f[i]&chosen[j])){
        seen|=1u<<j;
        if(owner[j]<0||go(go,owner[j],seen)){owner[j]=i;return true;}
       }
       return false;
      };
      for(int i=0;i<d;i++)if(!(miss[x]&(1u<<i))){Mask checked=0;if(!match(match,i,checked))return false;}
      vector<Mask> shore=chosen;
      for(int i=0;i<d;i++)if(miss[x]&(1u<<i))shore.push_back(f[i]|(1u<<17));
      Mask entire=0;
      for(Mask s:shore)entire|=s;
      if(popcount(entire)<11)return false;
      // A nineteen- or eighteen-subshore must respectively use eleven or ten labels.
      for(int a=0;a<20;a++){Mask u=0;for(int i=0;i<20;i++)if(i!=a)u|=shore[i];
       if(popcount(u)<11)return false;
       for(int b=a+1;b<20;b++){Mask v=0;for(int i=0;i<20;i++)if(i!=a&&i!=b)v|=shore[i];if(popcount(v)<10)return false;}
      }
      vector<Mask> known=chosen;known.push_back(exterior[x]);
      for(Mask a:f)known.push_back(a|(1u<<17));
      for(Mask a:known){
       int adj=0;
       for(Mask b:known)adj+=popcount(a&b)>=2;
       if(adj>14)return false;
      }
      if(reduced&&env->good(chosen,int(global)))return false;
      found=true;
      if(dump){dumpfile<<d<<" "<<model<<" "<<exterior[x]<<" "<<k;for(Mask a:chosen)dumpfile<<" "<<a;dumpfile<<'\n';return false;}
      return true;
     }
     if(strong && (ps.size()+chosen.size()<(size_t)need
        ||env->prefix(chosen,ps,need-chosen.size(),k)))return false;
     if(++nodes>(dump?2000000:10000))return true;
     for(size_t j=0;j+need-chosen.size()<=ps.size();j++){
      Mask v=ps[j];vector<Mask> next;
      for(size_t y=j+1;y<ps.size();y++){
       Mask w=ps[y];if(!(v&w))continue;
       bool ok=true;
       if(strong)ok=compatible[label[v]][label[w]];
       else for(Mask a:f)if(flower(v,w,a)){ok=false;break;}
       if(!ok)continue;
       for(Mask a:chosen)if(flower(v,w,a)){ok=false;break;}
       if(ok)next.push_back(w);
      }
      chosen.push_back(v);bool yes=self(self,next);chosen.pop_back();if(yes)return true;
     }
     return false;
    };
    if(extend(extend,pool)||found){if(nodes>(dump?2000000:10000))h[2]++;else h[1]++;if(k>top){top=k;witness=exterior[x];}}
   }
   cout<<d<<' '<<model<<" max_surviving "<<top<<" example "<<witness;
   for(auto [k,h]:out)cout<<" ["<<k<<','<<h[0]<<','<<h[1]<<','<<h[2]<<']';
   cout<<endl;
  }
 }
}
