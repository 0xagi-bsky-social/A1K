// Replay all two-color extensions by first fixing the red part and then
// filling each remaining class with its compatible blue part.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
struct Check{
 int k,h;vector<int> b,e,red,blue,nearR,nearB,order,tail;
 long long pairs=0,maximal=0;array<uint64_t,55> G{};
 bool adj(int a,int b)const{int v=(a-b+h)%h;return k<=v&&v<2*k;}
 void graph(){
  vector<int> cls{-1,-1},col{1,2};G.fill(0);
  for(int i=0;i<h;i++)for(int x=0;x<b[i];x++){cls.push_back(i);col.push_back(x<red[i]?1:x<red[i]+blue[i]?2:0);}
  auto edge=[&](int a,int z){G[a]|=1ull<<z;G[z]|=1ull<<a;};
  edge(0,1);
  for(int a=2;a<55;a++){
   if(col[a])edge(col[a]-1,a);
   for(int z=2;z<a;z++)if(adj(cls[a],cls[z])&&!(col[a]&&col[a]==col[z]))edge(a,z);
  }
  int deficit=0;
  for(auto N:G){assert(popcount(N)<=20);deficit+=20-popcount(N);}
  assert(deficit==10);
  for(int i=0;i<55;i++)for(int j=0;j<i;j++)if(!(G[i]>>j&1)&&!(G[i]&G[j]))return;
  maximal++;
 }
 void second(int j,int nr,int nb,int redcost,int fixed){
  if(nb>19||nr+nb+tail[j]<28||nr+nb>34)return;
  int lower=redcost+fixed;
  for(int y=0;y<j;y++){int i=order[y];lower+=blue[i]*max(0,e[i]+nearB[i]-1);}
  for(int y=j;y<h;y++){int i=order[y];lower+=(b[i]-red[i])*max(0,e[i]-1);}
  if(lower>6)return;
  if(j==h){
   for(int i=0;i<h;i++)if(blue[i]&&e[i]+nearB[i]==0)return;
   if(lower!=nr+nb-28||nr>nb)return;
   pairs++;graph();return;
  }
  int i=order[j];
  for(int x=0;x<=b[i]-red[i];x++){
   blue[i]=x;
   for(int z=0;z<h;z++)if(adj(i,z))nearB[z]+=x;
   second(j+1,nr,nb+x,redcost,fixed+(b[i]-red[i]-x)*e[i]);
   for(int z=0;z<h;z++)if(adj(i,z))nearB[z]-=x;
  }blue[i]=0;
 }
 void first(int j,int nr){
  if(nr>17||nr+tail[j]<9)return;
  int lower=0;
  for(int y=0;y<h;y++){int i=order[y];lower+=red[i]*max(0,e[i]+nearR[i]-1)+(b[i]-red[i])*max(0,e[i]-1);}
  if(lower>6)return;
  if(j==h){
   int cost=0;for(int i=0;i<h;i++){if(red[i]&&e[i]+nearR[i]==0)return;cost+=red[i]*(e[i]+nearR[i]-1);}
   second(0,nr,0,cost,0);return;
  }
  int i=order[j];
  for(int x=0;x<=b[i];x++){red[i]=x;for(int z=0;z<h;z++)if(adj(i,z))nearR[z]+=x;
   first(j+1,nr+x);for(int z=0;z<h;z++)if(adj(i,z))nearR[z]-=x;}
  red[i]=0;
 }
 void run(){
  red.assign(h,0);blue=nearR=nearB=red;order.resize(h);iota(order.begin(),order.end(),0);
  stable_sort(order.begin(),order.end(),[&](int u,int v){return e[u]>e[v];});
  tail.assign(h+1,0);for(int j=h-1;j>=0;j--)tail[j]=tail[j+1]+b[order[j]];
  first(0,0);
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 2;ifstream input(argv[1]);int k,c=0;long long pairs=0,maximal=0;
 while(input>>k){Check v;v.k=k;v.h=3*k-1;v.e.resize(v.h);v.b.resize(v.h);for(int& x:v.e)input>>x;for(int& x:v.b)input>>x;
 v.run();++c;pairs+=v.pairs;maximal+=v.maximal;cout<<c<<" "<<v.pairs<<" "<<v.maximal<<endl;}
 cout<<"total models "<<c<<" compatible "<<pairs<<" maximal "<<maximal<<endl;
}
