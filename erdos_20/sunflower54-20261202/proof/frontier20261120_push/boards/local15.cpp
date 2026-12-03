// Enumerate every possible outside fibre vector at every row of a complete 15-link.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;using U=unsigned;
int main(int argc,char**argv){
 if(argc!=2)return 2;ifstream file(argv[1]);set<array<int,4>> tok;array<int,4> z;
 while(file>>z[0]>>z[1]>>z[2]>>z[3])tok.insert(z);
 int c;while(cin>>c){vector<U>star(15);for(auto&r:star)cin>>r;
  for(U r:star){vector<U>where;for(U a=r;a;a&=a-1)where.push_back(a&-a);if(where.size()!=3)return 3;
   array<int,16> used{};for(U s:star){int m=8;for(int i=0;i<3;i++)if(s&where[i])m|=1<<i;++used[m];}
   vector<array<int,7>> good;array<int,8> ext{};
   auto dfs=[&](auto&&self,int t,int total,int close)->void{
    if(close>14)return;
    if(t<8){int pt=popcount((U)t);for(int k=0;k<=array<int,4>{0,8,3,1}[pt];k++){
     ext[t]=k;self(self,t+1,total+k,close+(pt>=2?k:0));}return;}
    ext[0]=42-total;if(ext[0]<13||ext[0]>20)return;array<int,16> f=used;
    for(int i=0;i<8;i++)f[i]=ext[i];array<int,4> ds{};int high=0;
    for(int i=0;i<4;i++){for(int j=1;j<16;j++)if(j>>i&1)ds[i]+=f[j];high+=ds[i]==16;
     if(ds[i]<6||ds[i]>16||f[1<<i]>8)return;
     array<int,4> tks{};tks[0]=ds[i];int idx=1;
     for(int j=0;j<4;j++)if(j!=i)tks[idx++]=4*f[15^(1<<j)]+f[(1<<i)|(1<<j)];
     sort(tks.begin()+1,tks.end());if(!tok.count(tks))return;
    }
    if(high>1)return;
    for(int subset=1;subset<16;subset++){int width=popcount((U)subset);if(width!=2&&width!=3)continue;
     int uni=0;for(int mask=1;mask<16;mask++)if(mask&subset)uni+=f[mask];if(uni<(width==2?18:29))return;}
    array<int,7> row;copy(ext.begin()+1,ext.end(),row.begin());good.push_back(row);
   };
   int initial=0;for(int j=0;j<16;j++)if(popcount((U)j)>=2)initial+=used[j];
   dfs(dfs,1,0,initial);cout<<c<<" "<<r<<" "<<good.size()<<"\n";
   for(auto row:good){for(int v:row)cout<<v<<' ';cout<<'\n';}
  }
 }
}
