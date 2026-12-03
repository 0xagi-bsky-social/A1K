// Exact support-eighteen weight envelope, from cost constraints on residual three-sets.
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
 if(argc!=2)return 2;ifstream input(argv[1]);assert(input);
 array<array<array<int,15>,19>,2> maxW{};array<array<array<int,19>,15>,2> hist{};string line;
 while(getline(input,line)){
  istringstream ss(line);int d;int z;ss>>d;if(d<5||d>14)continue;vector<unsigned>E;unsigned used=0;
  while(ss>>z){E.push_back(z);used|=z;}if(bit_width(used)>17)continue;
  int W=0;vector<int>C;
  for(unsigned v:E){int h=0;for(unsigned t:E){int k=popcount(t&v);h+=k;W+=6-3*k+k*(k-1);}C.push_back(h-3);}
  for(int N:{55,56}){
   int e=N-55;vector<pair<unsigned,int>> constraints;bool impossible=false;unsigned forced=0;
   for(int j=0;j<d;++j){int deficit=C[j]-(2*d+97-2*N);if(deficit>3){impossible=true;break;}if(deficit>0) constraints.emplace_back(E[j],deficit);if(deficit==3)forced|=E[j];}
   if(impossible)continue;
   int result=popcount(used);
   auto search=[&](auto&&dfs,unsigned H)->void{
    if(popcount(H)>=result)return;
    unsigned need=0;int rank=0;
    for(auto [x,k]:constraints){int r=k-popcount(x&H);if(r>rank){rank=r;need=x&~H;}}
    if(!need){result=popcount(H);return;}
    if(popcount(H)+rank>=result)return;
    // To meet the chosen residual constraint, at least one of the available points is necessary.
    for(unsigned v=need;v;v&=v-1)dfs(dfs,H|(v&-v));
   };
   search(search,forced);++hist[e][d][result];
   for(int h=result+(d==14);h<=18;++h)maxW[e][h][d]=max(maxW[e][h][d],W);
  }
 }
 for(int e:{0,1}){
  for(int h=0;h<=18;++h){cout<<55+e<<" caps "<<h;for(int d=5;d<=14;++d)cout<<' '<<maxW[e][h][d];cout<<'\n';}
  for(int d=5;d<=14;++d){cout<<55+e<<" min "<<d;for(int h=0;h<=18;++h)cout<<' '<<hist[e][d][h];cout<<'\n';}
 }
}
