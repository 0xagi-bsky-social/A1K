// Recover all labelled pair and triple trace cells of each sorted token quadruple.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using LL=long long;
using Four=array<int,4>;
using Tri=array<int,3>;
constexpr LL absent=-4000000000000000LL;
int main(int argc,char**argv){
 if(argc!=7)return 2;
 ifstream p(argv[1]),rows(argv[2]);ofstream result(argv[3]);assert(p&&rows&&result);
 LL scale,v,h,B;int n,m;p>>scale>>v>>h>>B>>n>>m;
 vector<Four> tokens(n);vector<LL> z(n);
 for(int i=0;i<n;i++){for(int&x:tokens[i])p>>x;p>>z[i];}
 map<Four,int> name;for(int i=0;i<n;i++)name.emplace(tokens[i],i);
 set<Four> alphabet;ifstream file55(argv[5]);Four x;while(file55>>x[0]>>x[1]>>x[2]>>x[3]){sort(x.begin(),x.end());alphabet.insert(x);}
 assert(!alphabet.empty());ofstream deckRows(argv[6]);long long excluded=0,retained=0;
 vector<vector<LL>> bound(3*n,vector<LL>(3*n,absent));
 vector<vector<Tri>> perms(n);
 for(int i=0;i<n;i++){
   Tri a{tokens[i][1],tokens[i][2],tokens[i][3]};
   do{perms[i].push_back(a);}while(next_permutation(a.begin(),a.end()));
 }
 set<pair<int,int>> dset;Four r;LL weight;long long count=0,marked=0;
 while(rows>>r[0]>>r[1]>>r[2]>>r[3]>>weight){
  int port[4][4]={};int versions=0;
  auto assign=[&](auto&& self,int i)->void{
   if(i==4){
    versions++;
    int gs=0,usum=0;int us[4],degree[4];
    for(int k=0;k<4;k++){auto tok=tokens[r[k]];degree[k]=tok[0];int u=tok[0]-1,rep=0;
       for(int x=1;x<=3;x++){rep+=tok[x]/4;u-=tok[x]/4+tok[x]%4;}us[k]=u;usum+=u;gs+=3*(tok[0]+u)-rep;}
    assert(!(gs%6));int g=57-gs/6;
    for(int k=0;k<4;k++)if((degree[k]<=7||g<=19)&&usum-us[k]+2*g>59)goto after_degrees;
    if(*min_element(degree,degree+4)<8)goto after_degrees;
    for(int mask=0;mask<15;mask++){
      int sz=__builtin_popcount((unsigned)mask),cnt=0;
      if(!mask)cnt=g;
      if(sz==1)cnt=us[__builtin_ctz((unsigned)mask)];
      if(sz==2){int first=__builtin_ctz((unsigned)mask),second=__builtin_ctz((unsigned)(mask&(mask-1)));cnt=port[first][second]%4;}
      if(sz==3){int q=__builtin_ctz((unsigned)(15^mask)),i=__builtin_ctz((unsigned)mask);cnt=port[i][q]/4;}
      if(!cnt)continue;
      Four shifted;bool valid=true;
      for(int i=0;i<4;i++){
        Four y{degree[i]-((mask>>i)&1),0,0,0};int k=1;
        for(int j=0;j<4;j++)if(i!=j){
          int v=port[i][j];v-=mask==((1<<i)|(1<<j));v-=4*(mask==(15^(1<<j)));y[k++]=v;
        }sort(y.begin()+1,y.end());auto it=name.find(y);if(it==name.end()){valid=false;break;}shifted[i]=it->second;
      }
      if(valid){sort(shifted.begin(),shifted.end());valid=alphabet.count(shifted);}
      if(!valid){excluded++;goto after_degrees;}
    }
    retained++;
    for(int i:r)deckRows<<i<<' ';
    for(int i=0;i<4;i++){Tri lab{};int c=0;for(int j=0;j<4;j++)if(j!=i)lab[c++]=8*degree[j]+port[i][j];
     sort(lab.begin(),lab.end());int t=degree[i];for(int a:lab)t=128*t+a;deckRows<<t<<' ';}
    deckRows<<'\n';
    for(int a=0;a<4;a++){array<int,3> os;int j=0;for(int i=0;i<4;i++)if(i!=a)os[j++]=i;
       do{int code=0,degrees=0;for(int i:os){code=8*code+port[a][i];degrees=9*degrees+15-degree[i];}
         dset.emplace(512*degree[a]+code,degrees);}while(next_permutation(os.begin(),os.end()));
    }
    after_degrees:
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
 ofstream degreeOut(argv[4]);assert(degreeOut);for(auto [code,degree]:dset)degreeOut<<code<<' '<<degree<<'\n';
 int edges=0;for(auto&row:bound)edges+=count_if(row.begin(),row.end(),[](LL w){return w!=absent;});
 result<<scale<<' '<<v<<' '<<h<<" 0 "<<n<<' '<<edges<<'\n';
 for(int t=0;t<n;t++){for(auto x:tokens[t])result<<x<<' ';result<<z[t]<<'\n';}
 for(int a=0;a<3*n;a++)for(int b=0;b<3*n;b++)if(bound[a][b]!=absent)result<<a<<' '<<b<<' '<<bound[a][b]<<'\n';
 cout<<"excluded oriented cards "<<excluded<<" retained "<<retained<<" 55 alphabet "<<alphabet.size()<<" row types "<<count<<" all consistent labellings "<<marked<<" directed decorated pairs "<<edges<<endl;
}
