// Project all degree-nine sites consistently into each complete physical link.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;
using U=unsigned;
int main(int argc,char**argv){
 if(argc!=7)return 2;int highs=stoi(argv[3]),lows=stoi(argv[4]),slack=stoi(argv[5]),branch=stoi(argv[6]);
 ifstream in(argv[1]);ofstream out(argv[2]); string line;map<vector<int>,int> bank;array<int,15> cap{0,0,0,0,0,0,0,0,288,359,442,533,636,741,858};
 while(getline(in,line)){
  istringstream fin(line);int d;U m;fin>>d;if(d<9||d>14||(branch==0&&d!=9&&d!=13&&d!=14))continue;
  vector<U>E;U board=0;while(fin>>m){E.push_back(m);board|=m;}int n=bit_width(board);if(n>17)continue;
  int k=lows-(d==9),h=highs-(d==14);if(d==9&&17-n<k)continue;
  int W=0;vector<int>B,C,un;
  for(U y:E){int b=0,c=-3,u=0;for(U z:E){int t=popcount(y&z);b+=array<int,4>{6,3,2,3}[t];c+=t;u+=t==0;}B.push_back(b);C.push_back(c);un.push_back(u);W+=b;}
  if(W<cap[d]-slack)continue;
  vector<U> slots(n);for(int i=0;i<d;++i)for(U y=E[i];y;y&=y-1)slots[countr_zero(y)]|=1u<<i;
  auto accept=[&](U L,U rows){
   vector<pair<U,int>> cons;U force=0;
   for(int i=0;i<d;++i){int gap=C[i]-2*d+15+4*popcount(E[i]&L);U v=E[i]&~L;if(gap>popcount(v))return;
    if(gap>0)cons.emplace_back(v,gap);if(gap&&gap==popcount(v))force|=v;
   }
   auto feasible=[&](auto&&self,U mask)->bool{
    int left=h-popcount(mask);if(left<0)return false;U pick=0;int want=0;
    for(auto [s,x]:cons){int y=x-popcount(s&mask);if(y>want){want=y;pick=s&~mask;}}
    if(want>left)return false;if(!want)return true;
    for(U p=pick;p;p&=p-1)if(self(self,mask|(p&-p)))return true;return false;
   };
   if(!feasible(feasible,force))return;
   vector<int> key{d};for(int i=0;i<d;++i){int present=d==9 || ((rows>>i)&1);key.push_back(((d*100+B[i])*16+un[i])*2+present);}
   sort(key.begin()+1,key.end());bank[key]=max(W,bank[key]);
  };
  auto choose=[&](auto&&self,int start,int chosen,U L,U rows)->void{
   if(k-chosen<=17-n)accept(L,rows);
   if(chosen==k||d==9)return;
   for(int s=start;s<n;++s)if(!(rows&slots[s]))self(self,s+1,chosen+1,L|(1u<<s),rows|slots[s]);
  };
  choose(choose,0,0,0,0);
 }
 for(auto&[key,w]:bank){out<<key[0]<<' '<<w;for(int i=1;i<(int)key.size();++i)out<<' '<<key[i];out<<'\n';}
 cout<<"patterns "<<bank.size()<<'\n';
}
