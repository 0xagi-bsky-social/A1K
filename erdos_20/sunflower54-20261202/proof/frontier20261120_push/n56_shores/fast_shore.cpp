// Certified integer covers of traces of members outside a complete marked shore.
#include <algorithm>
#include <bit>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
using namespace std;using Mask=unsigned;
struct Bound { int cap,type;unsigned a,b;vector<int> ids;};
int main(int argc,char**argv){
 int h=stoi(argv[1]);string line;int id=-1;
 while(getline(cin,line)){
  id++;for(char&c:line)if(c<'0'||c>'9')c=' ';stringstream ss(line);Mask origin,a;ss>>origin;vector<Mask> H;while(ss>>a)H.push_back(a);if(H.size()!=size_t(h))return 2;
  Mask U=0;for(Mask x:H)U|=x;int n=bit_width(U);vector<Mask>T,M;vector<int>ub;
  auto build=[&](Mask x){
   int k=popcount(x),d=0;Mask m=0;for(int i=0;i<h;i++){
    Mask v=x&H[i];if(!v)m|=1u<<i;if(v==x)d++;
    for(int j=0;j<i;j++)if(v==(H[i]&H[j])&&v==(x&H[j]))return;
   }
   int b=k==0?19:(k==1?20:k==2?6:2)-d;
   if(k&&d)b=min(b,k==1?10:k==2?3:1);
   b=min({b,19,20-h+popcount(m)});
   if(!m){if(h==20)return;b=2;}
   if(b>0){T.push_back(x);M.push_back(m);ub.push_back(b);}
  };
  build(0);for(int i=0;i<n;i++){build(1u<<i);for(int j=0;j<i;j++) {build(1u<<i|1u<<j);for(int k=0;k<j;k++)build(1u<<i|1u<<j|1u<<k);}}
  vector<Bound>C;map<Mask,vector<int>>subset;vector<vector<int>> allhit(1);
  for(int j=0;j<int(T.size());j++) {for(Mask s=T[j];s;s=(s-1)&T[j])subset[s].push_back(j);if(!M[j])allhit[0].push_back(j);}
  for(auto &[s,g]:subset){int k=popcount(s);int b=k==1?20:k==2?6:2;for(Mask x:H)b-=(x&s)==s;C.push_back({b,1,s,0,g});}
  for(int i=0;i<h;i++){
   map<Mask,vector<int>>groups;for(int j=0;j<int(T.size());j++)groups[T[j]&H[i]].push_back(j);
   for(auto&[v,g]:groups){int k=popcount(v),q=k==0?19:k==1?10:k==2?3:1;for(int j=0;j<h;j++)if(j!=i)q-=(H[j]&H[i])==v;C.push_back({q,2,unsigned(i),v,g});}
  }
  if(h==19&&!allhit[0].empty())C.push_back({2,3,0,0,allhit[0]});
  int N=T.size();vector<vector<char>> compatible(N,vector<char>(N));vector<int> degree(N);
  for(int i=0;i<N;i++)for(int j=0;j<i;j++)if((T[i]&T[j])||(M[i]&M[j])){compatible[i][j]=compatible[j][i]=1;degree[i]++;degree[j]++;}
  auto addclique=[&](vector<int>&g){Mask z=0;for(int i:g)z|=M[i];C.push_back({min(19,20-h+popcount(z)),4,0,0,g});};
  for(int i=0;i<N;i++)for(int mode=0;mode<3;mode++){
   vector<int>ord;for(int j=0;j<N;j++)if(compatible[i][j])ord.push_back(j);
   auto key=[&](int j){int w=popcount(M[j]|M[i]);return mode==0?pair(w,-degree[j]):mode==1?pair(-degree[j],w):pair(-j,0);};
   stable_sort(ord.begin(),ord.end(),[&](int u,int v){return key(u)<key(v);});
   vector<int>g{i};for(int j:ord){bool ok=true;for(int v:g)if(!compatible[j][v]){ok=false;break;}if(ok)g.push_back(j);}addclique(g);
  }
  int best=accumulate(ub.begin(),ub.end(),0);vector<int>rating;
  for(int mode=0;mode<3;mode++){
   vector<char> rem(N,1);vector<int> use;int total=accumulate(ub.begin(),ub.end(),0);
   while(total>=54-h){int bi=-1,delta=0,score=0;
    for(int i=0;i<int(C.size());i++) {int take=-C[i].cap;for(int j:C[i].ids)if(rem[j])take+=ub[j];if(take<=0)continue;int s=mode==0?take:mode==1?take*1000/(1+C[i].cap):take*100/(1+int(C[i].ids.size()));if(s>score){score=s;delta=take;bi=i;}}
    if(bi<0)break;total-=delta;use.push_back(bi);for(int j:C[bi].ids)rem[j]=0;
   }
   if(total<best){best=total;rating=use;}if(best<54-h)break;
  }
  cout<<id<<' '<<best<<' '<<rating.size();for(int i:rating){auto &b=C[i];cout<<' '<<b.type;if(b.type==1)cout<<' '<<b.a;if(b.type==2)cout<<' '<<b.a<<' '<<b.b;if(b.type==4){cout<<' '<<b.ids.size();for(int j:b.ids)cout<<' '<<T[j];}}cout<<'\n';
 }
}
