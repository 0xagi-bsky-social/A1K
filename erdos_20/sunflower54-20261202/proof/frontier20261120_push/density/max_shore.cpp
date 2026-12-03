// Point root is maximum in the shore. Its actual ambient star may have 16 members.
#include "shore_environment.hpp"
#include "shore_cap_map.hpp"
#include <array>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <memory>
#include <sstream>
using namespace std;
bool flower(Mask a,Mask b,Mask c){return (a&b)==(a&c)&&(a&c)==(b&c);}
int main(int argc,char**argv){
 filesystem::path root=filesystem::absolute(argv[1]);int k=stoi(argv[2]);long long budget=stoll(argv[3]);
 ifstream fin(k<10?root/("all_low_"+to_string(k)+".txt"):root.parent_path()/"stars"/("eligible_"+to_string(k)+".txt"));
 ofstream out(argv[4]);if(!fin||!out)return 2;
 vector<Mask> all;for(Mask r=0;r<(1u<<17);r++)if(popcount(r)==4)all.push_back(r);
 std::map<int,int> hc;if(argc>7&&string(argv[7])=="cap"){ifstream input(root/("hidden_"+to_string(k)+".txt"));int id,cap;while(input>>id>>cap)hc[id]=cap;if(hc.empty())return 5;}
 int inside=argc>8?stoi(argv[8])-5:13;if(inside<11||inside>13)return 6;
 std::unique_ptr<ShoreCapMap> joint;
 if(argc>9&&std::string(argv[9])=="joint")joint=std::make_unique<ShoreCapMap>(root,k);
 Mask unavailable=((1u<<13)-1)^((1u<<inside)-1);
 string l;int m=-1;const Mask r=15u<<13;int need=20-k;
 while(getline(fin,l)){m++;if(argc>6&&(m<stoi(argv[5])||m>=stoi(argv[6])))continue;stringstream s(l);vector<Mask> f;Mask a;while(s>>a)f.push_back(a);
  if(bit_width(*max_element(f.begin(),f.end()))>inside)continue;
  if(k==9 && all_of(f.begin(),f.end(),[&](Mask z){return all_of(f.begin(),f.end(),[&](Mask y){return (y&z)!=0;});}))continue;
  array<int,13> cls{};
  for(int j=0;j<13;j++){
   cls[j]=j;
   for(int i=0;i<j;i++){
    bool ok=true;
    for(Mask z:f){
     Mask swap=z;
     if(((z>>i)^(z>>j))&1)swap^=(1u<<i)|(1u<<j);
     if(find(f.begin(),f.end(),swap)==f.end()){ok=false;break;}
    }
    if(ok){cls[j]=cls[i];break;}
   }
  }
  array<int,13> deg{};for(Mask z:f)for(int j=0;j<13;j++)deg[j]+=bool(z&(1u<<j));
  vector<Mask> pool;for(Mask x:all)if(!(x&(r|unavailable))&&all_of(f.begin(),f.end(),[&](Mask z){return (x&z)!=0;}))pool.push_back(x);
  vector<vector<char>> compat(pool.size(),vector<char>(pool.size()));array<int,8192> index{};
  for(int i=0;i<(int)pool.size();i++){index[pool[i]]=i;for(int j=0;j<i;j++){
   Mask x=pool[i],y=pool[j];bool ok=x&y;if(ok)for(Mask z:f)if(flower(x,y,z)){ok=false;break;}compat[j][i]=ok;}}
  int cap=hc.empty()?16:hc.at(m);ShoreEnvironment env(all,f,r,cap-k);env.baseline&=env.trace(unavailable,0);vector<Mask> chosen;
  long long nodes=0,live=0,pre=0,complete=0;
  auto dfs=[&](auto&& self,const vector<Mask>& cand)->void{
   if(nodes>budget)return;
   nodes++;
   if(joint&&chosen.size()>=3&&((chosen.size()&1)||int(chosen.size())+2>=need)
      && joint->lacks_incidence(f,chosen,inside,cap,chosen.size()==size_t(need))){pre++;return;}
   if(chosen.size()==(size_t)need){
    complete++;
    vector<Mask> H=chosen;for(Mask z:f)H.push_back(z|(1u<<17));
    for(int i=0;i<20;i++){
     Mask u=0;for(int a=0;a<20;a++)if(a!=i)u|=H[a];if(popcount(u)<11)return;
     for(int j=0;j<i;j++){Mask v=0;for(int a=0;a<20;a++)if(a!=i&&a!=j)v|=H[a];if(popcount(v)<10)return;}
    }
    for(Mask x:H){int close=0;for(Mask y:H)close+=popcount(x&y)>=2;if(close>14)return;}
    if(env.good(chosen,hc.empty()?1:2))return;
    live++;out<<k<<' '<<m;for(Mask z:chosen)out<<' '<<z;out<<'\n';return;
   }
   int remain=need-int(chosen.size());if(cand.size()<size_t(remain))return;
   if(k==8){
    int potential_peaks=1;
    for(int j=0;j<13;j++) {
     int add=0;for(Mask v:cand)add+=bool(v&(1u<<j));
     potential_peaks+=deg[j]+min(remain,add)>=8;
    }
    if(potential_peaks<2)return;
   }
   // Color the ordinary compatibility graph. One class contributes at most
   // one vertex to a valid shore, independently of its triple constraints.
   vector<vector<int>> independent;
   for(Mask v:cand){
    int i=index[v],color=0;
    while(color<(int)independent.size()&&any_of(independent[color].begin(),independent[color].end(),[&](int j){return compat[min(i,j)][max(i,j)];}))color++;
    if(color==(int)independent.size())independent.emplace_back();
    independent[color].push_back(i);
    if((int)independent.size()>=remain)break;
   }
   if((int)independent.size()<remain)return;
   if(chosen.size()>=2&&env.prefix(chosen,cand,remain,k,int(k<=11 && ((chosen.size()&1)||remain<=2)))){pre++;return;}
   array<unsigned,13> sig{};
   for(int x=0;x<13;x++)for(Mask a:chosen)sig[x]=2*sig[x]+((a>>x)&1);
   vector<Mask> before(13);
   for(int b=0;b<13;b++)for(int a=0;a<b;a++)if(cls[a]==cls[b]&&sig[a]==sig[b])before[b]|=1u<<a;
   for(int i=0;i+remain<=int(cand.size());i++){
    Mask v=cand[i];bool ok=true;
    for(int j=0;j<13;j++)if((v>>j&1)&&(before[j]&~v)){ok=false;break;}
    if(!ok)continue;for(int j=0;j<13;j++)if((v>>j&1)&&deg[j]==k){ok=false;break;}if(!ok)continue;
    vector<Mask> next;for(size_t j=i+1;j<cand.size();j++){Mask w=cand[j];
     if(!compat[index[v]][index[w]])continue;
     if(any_of(chosen.begin(),chosen.end(),[&](Mask z){return flower(v,w,z);}))continue;
     next.push_back(w);
    }
    for(int j=0;j<13;j++)deg[j]+=bool(v&(1u<<j));chosen.push_back(v);self(self,next);chosen.pop_back();for(int j=0;j<13;j++)deg[j]-=bool(v&(1u<<j));
    if(nodes>budget)return;
   }
  };
  dfs(dfs,pool);cout<<k<<' '<<m<<" pool "<<pool.size()<<" nodes "<<nodes<<" prefix "<<pre<<" complete "<<complete<<" live "<<live<<" budget "<<(nodes>budget)<<endl;
 }
}
