// Independent reconstruction from site multiplicities and masks of the complete link incidence columns.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;using U=unsigned;
int main(int argc,char**argv){
 if(argc!=7)return 2;ifstream in(argv[1]);ofstream out(argv[2]);int h=stoi(argv[3]),s=stoi(argv[4]),loss=stoi(argv[5]),branch=stoi(argv[6]);
 array<int,15> lim{0,0,0,0,0,0,0,0,288,359,442,533,636,741,858};
 string line;map<vector<int>,int> table;
 while(getline(in,line)){
  istringstream is(line);int d,m;is>>d;if(d<9||d>14||(!branch&&d!=9&&d!=13&&d!=14))continue;
  vector<U> e,inc(17);U board=0;while(is>>m){e.push_back(m);board|=m;}int n=bit_width(board);
  if(n>17)continue;for(int j=0;j<d;++j)for(int i=0;i<n;++i)if(e[j]>>i&1)inc[i]|=1u<<j;
  int nh=h-(d==14),nl=s-(d==9);if(d==9&&n+nl>17)continue;
  vector<int>B(d),u(d),cost(d);int W=0;
  for(int j=0;j<d;++j){
   U any=0;int v=0,dd=0;for(U q=e[j];q;q&=q-1){int a=countr_zero(q);any|=inc[a];v+=popcount(inc[a]);for(U r=e[j]>>(a+1);r;r&=r-1)dd+=popcount(inc[a]&inc[a+1+countr_zero(r)]);}
   cost[j]=v-3;u[j]=d-popcount(any);B[j]=6*d-3*v+2*dd;W+=B[j];
  }
  if(W<lim[d]-loss)continue;
  U boardEnd=1u<<n,L=0;
  for(unsigned count=0;count<=nl;++count){
   if(count+(17-n)<nl||(d==9&&count>0))continue;
   unsigned m=count?(1u<<count)-1:0;
   do{
    L=m;U covered=0;bool ok=true;for(U q=L;q;q&=q-1){U flag=inc[countr_zero(q)];if(flag&covered){ok=false;break;}covered|=flag;}
    if(ok){
     vector<pair<U,int>> needs;U forced=0;
     for(int j=0;j<d;++j){int need=cost[j]-(2*d-15)+4*((covered>>j)&1);U cand=e[j]^(e[j]&L);if(need>popcount(cand)){ok=false;break;}if(need>0)needs.emplace_back(cand,need);}
     auto go=[&](auto&&self,int k,U H)->bool{
      if(popcount(H)>nh)return false;
      for(;k<(int)needs.size();++k){auto [Q,b]=needs[k];int missing=b-popcount(Q&H);if(missing<=0)continue;
       U free=Q&~H;for(U r=free;r;r=(r-1)&free)if(popcount(r)==missing&&self(self,k+1,H|r))return true;return false;}
      return true;
     };
     if(ok&&go(go,0,forced)){
      vector<int> key{d};for(int j=0;j<d;++j)key.push_back(2*(16*(100*d+B[j])+u[j])+(d==9||((covered>>j)&1)));
      sort(key.begin()+1,key.end());table[key]=max(W,table[key]);}
    }
    if(count==0)break;U bit=m&-m,next=m+bit;m=((next^m)/bit>>2)|next;
   }while(m<boardEnd);
  }
 }
 for(auto &[k,w]:table){out<<k[0]<<' '<<w;for(int i=1;i<(int)k.size();++i)out<<' '<<k[i];out<<'\n';}
}
