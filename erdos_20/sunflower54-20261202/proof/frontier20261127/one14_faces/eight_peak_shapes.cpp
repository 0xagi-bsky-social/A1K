// In the exactly-eight-maximum sector each lowest site meets each of the eight maxima in a 2K2 graph.
#include <array>
#include <algorithm>
#include <fstream>
#include <bit>
#include <sstream>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char**argv){ifstream f(argv[1]);string l;int best[6][15][7]{};while(getline(f,l)){
 istringstream s(l);int d,x;s>>d;if(d<8||d>14)continue;vector<unsigned>E;unsigned board=0;while(s>>x){E.push_back(x);board|=x;}int n=bit_width(board);if(n>17)continue;
 int W=0;vector<unsigned>slot(n);for(int i=0;i<d;++i){for(unsigned u=E[i];u;u&=u-1)slot[countr_zero(u)]|=1u<<i;for(unsigned y:E)W+=array<int,4>{6,3,2,3}[popcount(E[i]&y)];}
 if(d==14&&W>854)continue;
 vector<unsigned>good;for(int i=0;i<n;++i){unsigned z=slot[i];if(popcount(z)!=2)continue;int a=countr_zero(z),b=bit_width(z)-1;if((E[a]&E[b])==(1u<<i))good.push_back(z);}
 auto walk=[&](auto&&self,int start,int k,unsigned rows)->void{
  for(int low=1;low<=5;++low){int neighbors=low-(d==8);if(k>neighbors||neighbors-k>17-n)continue;
   if(d<13&&k)continue;if(d==14&&k!=neighbors)continue;
   best[low][d][k]=max(best[low][d][k],W);}
  if(k==5)return;for(int i=start;i<(int)good.size();++i)if(!(rows&good[i]))self(self,i+1,k+1,rows|good[i]);
 };walk(walk,0,0,0);
}for(int lo=1;lo<=5;++lo)for(int d=8;d<=14;++d){cout<<lo<<' '<<d;for(int k=0;k<7;++k)cout<<' '<<best[lo][d][k];cout<<'\n';}}
