// Reconstruct all maximum local weights using multiplicities of coordinates and pairs.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 if(argc!=2)return 2;
 ifstream f(argv[1]);if(!f)return 3;
 int cap[24][15]{};string line;
 while(getline(f,line)){
  istringstream s(line);int d,x;s>>d;if(d<9||d>14)continue;
  vector<unsigned> rows;unsigned board=0;array<int,24> count{};array<array<int,24>,24> by{};
  while(s>>x){
   rows.push_back(x);board|=x;assert(popcount(unsigned(x))==3);
   for(int a=0;a<24;++a)if(x&(1<<a)){
    ++count[a];for(int b=a+1;b<24;++b)if(x&(1<<b))++by[a][b];
   }
  }
  assert(int(rows.size())==d);int W=6*d*d;
  for(int a=0;a<24;++a){
   W-=3*count[a]*count[a];
   for(int b=a+1;b<24;++b)W+=2*by[a][b]*by[a][b];
  }
  bool ok=true;
  for(unsigned r:rows){
   int overlap=0;for(int a=0;a<24;++a)if(r>>a&1)overlap+=count[a]-1;
   if(overlap>(d==14?14:2*d-13))ok=false;
  }
  if(!ok)continue;
  int span=popcount(board);
  for(int n=17;n<=23;++n)if(span+(d==14?3:1)<=n)cap[n][d]=max(cap[n][d],W);
 }
 for(int n=17;n<=23;++n){
  long long num=0;int U=0;
  // Enumerate multiplicities directly, retaining only the required 182 ordinary incidences.
  auto rec=[&](auto&& self,int d,int left,int incid,int w)->void{
   if(incid<d*left||incid>13*left)return;
   if(d==13){assert(incid==13*left);++num;U=max(U,w+left*cap[n][13]);return;}
   for(int k=0;k<=left;++k)self(self,d+1,left-k,incid-k*d,w+k*cap[n][d]);
  };
  rec(rec,9,n-3,182,3*cap[n][14]);
  cout<<n<<' '<<num<<' '<<U;for(int d=9;d<=14;++d)cout<<' '<<cap[n][d];cout<<'\n';
 }
}
