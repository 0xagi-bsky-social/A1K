// Exterior incidences of the 28 positive outsiders in a rooted Wagner case.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <vector>
using namespace std;
using HMask=unsigned;using Many=__uint128_t;
int sf(int a,int b,int c){return (a&b)==(a&c)&&(a&b)==(b&c);}
int rk(int v){return popcount(unsigned(v));}
struct Board{
 array<int,8> w{},E{};
 int nr=0,id=0;
 vector<int> members,qs,chosen;
 array<int,256> degrees{};
 array<array<Many,32>,32> pairKill{};
 array<Many,32> singleKill{};
 array<Many,8> slot{};
 array<HMask,32> adj{};
 array<array<HMask,32>,32> triples{};
 long long nodes=0,leaves=0,surv=0;
 bool feasible(Many live,bool strong){
   array<vector<int>,8> cols;
   array<int,256> must{},unit{};
   for(int i=0;i<int(qs.size());i++){
     int q=qs[i];int k=rk(q);int ub=(k==2?6:2)-degrees[q];
     if(degrees[q])ub=min(ub,k==2?3:1);unit[q]=ub;
   }
   for(int j=0;j<8;j++){
      int total=0,inter=255;
      for(int i=0;i<int(qs.size());i++)if(((live&slot[j])>>i)&1){
        int q=qs[i];if(unit[q]>0){inter&=q;total+=unit[q];cols[j].push_back(q);}
      }
      if(total<w[j])return false;
      for(int h=inter;h;h=(h-1)&inter)must[h]+=w[j];
   }
   for(int h=1;h<256;h++)if(must[h]){
      int r=rk(h);
      if(must[h]+degrees[h]>(r==1?16:r==2?6:2))return false;
   }
   for(int k:chosen){
      int h=members[k];array<int,256> used{};
      for(int l:chosen)if(l!=k)++used[h&members[l]];
      for(int i=0;i<8;i++){
         int hit=h&cols[i][0];bool fixed=true;
         for(int q:cols[i])if((q&h)!=hit){fixed=false;break;}
         if(fixed)used[hit]+=w[i];
      }
      for(int t=h;t;t=(t-1)&h){int r=rk(t);if(used[t]>(r==1?8:r==2?3:1))return false;}
      if(!strong)continue;
      // Hall's multi-set inequality for each collection of h-intersection
      // fibres induced by a subset of the eight positive outsider bags.
      array<unsigned,8> fibers{};array<int,16> cap{};int l=0;
      for(int t=h;t;t=(t-1)&h){
         int r=rk(t);cap[l]=(r==4?0:r==3?1:r==2?3:8);
         for(int u:chosen)if(u!=k&&(members[u]&h)==t)--cap[l];
         for(int i=0;i<8;i++)for(int q:cols[i])if((q&h)==t){fibers[i]|=1u<<l;break;}
         ++l;
      }
      array<unsigned,256> U{};array<int,256> num{};
      for(int J=1;J<256;J++){
        int lsb=countr_zero((unsigned)J),prev=J&(J-1);
        U[J]=U[prev]|fibers[lsb];num[J]=num[prev]+w[lsb];
        int budget=0;for(unsigned z=U[J];z;z&=z-1)budget+=cap[countr_zero(z)];
        if(budget<num[J])return false;
      }
   }
   return true;
 }
 void go(HMask can,Many live){
   int need=9-chosen.size();nodes++;if(popcount(can)<need)return;
   if(!feasible(live,need<=2))return;
   if(!need){leaves++;surv++;cerr<<id;for(int i:chosen)cerr<<" "<<members[i];cerr<<"\n";return;}
   while(popcount(can)>=need){int i=countr_zero(can);can&=can-1;HMask nxt=can&adj[i];Many nlive=live&~singleKill[i];
     for(int j:chosen){nxt&=~triples[i][j];nlive&=~pairKill[i][j];}
     int x=members[i];for(int h=x;h;h=(h-1)&x)++degrees[h];chosen.push_back(i);
     go(nxt,nlive);
     chosen.pop_back();for(int h=x;h;h=(h-1)&x)--degrees[h];
   }
 }
 void run(){
   for(int q=1;q<256;q++)if(rk(q)==2||rk(q)==3)qs.push_back(q);
   for(int i=0;i<8;i++)for(int j=0;j<int(qs.size());j++)if(!(qs[j]&~E[i]))slot[i]|=Many(1)<<j;
   for(int i=0;i<nr;i++){int h=members[i];
     for(int j=0;j<int(qs.size());j++)if(!(h&qs[j]))singleKill[i]|=Many(1)<<j;
     for(int j=0;j<nr;j++)if(j!=i){int k=members[j];if(h&k)adj[i]|=1u<<j;
       for(int t=0;t<nr;t++)if(t!=i&&t!=j&&sf(h,k,members[t]))triples[i][j]|=1u<<t;
       for(int t=0;t<int(qs.size());t++)if(sf(h,k,qs[t]))pairKill[i][j]|=Many(1)<<t;
     }
   }
   go(nr==32?~0u:(1u<<nr)-1,(Many(1)<<qs.size())-1);
   cout<<id<<" "<<nr<<" "<<nodes<<" "<<leaves<<" "<<surv<<endl;
 }
};
int main(){int n,id=0;while(cin>>n){Board b;b.id=id++;b.nr=n;b.members.resize(n);for(int&x:b.w)cin>>x;for(int&x:b.E)cin>>x;for(int&x:b.members)cin>>x;b.run();}}
