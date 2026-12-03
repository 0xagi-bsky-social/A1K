// Recover all labelled pair and triple trace cells of each sorted token quadruple.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using LL=long long;
using Four=array<int,4>;
using Tri=array<int,3>;
constexpr LL absent=-4000000000000000LL;
int main(int argc,char**argv){
 if(argc!=4)return 2;
 ifstream p(argv[1]),rows(argv[2]);ofstream result(argv[3]);assert(p&&rows&&result);
 LL scale,v,h,B;int n,m;p>>scale>>v>>h>>B>>n>>m;
 vector<Four> tokens(n);vector<LL> z(n);
 for(int i=0;i<n;i++){for(int&x:tokens[i])p>>x;p>>z[i];}
 vector<vector<LL>> bound(3*n,vector<LL>(3*n,absent));
 vector<vector<Tri>> perms(n);
 for(int i=0;i<n;i++){
   Tri a{tokens[i][1],tokens[i][2],tokens[i][3]};
   do{perms[i].push_back(a);}while(next_permutation(a.begin(),a.end()));
 }
 Four r;LL weight;long long count=0,marked=0;
 while(rows>>r[0]>>r[1]>>r[2]>>r[3]>>weight){
  int port[4][4]={};int versions=0;
  auto assign=[&](auto&& self,int i)->void{
   if(i==4){
    versions++;
    for(int a=0;a<4;a++)for(int b=0;b<a;b++){
     auto ix=[&](int a,int b){
      auto k=tokens[r[a]];return 3*r[a]+int(find(k.begin()+1,k.end(),port[a][b])-(k.begin()+1));
     };
     int u=ix(a,b),v=ix(b,a);bound[u][v]=bound[v][u]=max(bound[u][v],weight);
    }return;
   }
   for(auto a:perms[r[i]]){
    int k=0;bool good=true;
    for(int j=0;j<4;j++)if(i!=j){port[i][j]=a[k++];
     if(j<i && (port[i][j]%4!=port[j][i]%4))good=false;
     for(int t=0;t<i;t++)if(t!=j && (port[i][j]/4!=port[t][j]/4))good=false;
    }
    if(good)self(self,i+1);
   }
  };
  assign(assign,0);assert(versions);marked+=versions;count++;
 }
 int edges=0;for(auto&row:bound)edges+=count_if(row.begin(),row.end(),[](LL w){return w!=absent;});
 result<<scale<<' '<<v<<' '<<h<<" 0 "<<n<<' '<<edges<<'\n';
 for(int t=0;t<n;t++){for(auto x:tokens[t])result<<x<<' ';result<<z[t]<<'\n';}
 for(int a=0;a<3*n;a++)for(int b=0;b<3*n;b++)if(bound[a][b]!=absent)result<<a<<' '<<b<<' '<<bound[a][b]<<'\n';
 cout<<"row types "<<count<<" all consistent labellings "<<marked<<" directed decorated pairs "<<edges<<endl;
}
