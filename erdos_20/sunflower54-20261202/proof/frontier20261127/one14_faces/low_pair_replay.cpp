#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
using namespace std;
int main(){
 for(auto [d0,d1]:{pair{8,10},pair{9,9}}){
  long long pre=0,final=0;
  for(int d2=8;d2<=14;++d2)for(int d3=d2;d3<=14;++d3)for(int mask=0;mask<16;++mask){
   int t=__builtin_popcount(mask);array<int,4> tr;
   for(int i=0;i<4;++i){tr[i]=t-((mask>>i)&1);}
   for(int u0=0;u0<=d0-1;++u0)for(int u1=0;u1<=d1-1;++u1)for(int q=0;q<=3;++q){
    int a=d0-1-u0-tr[0]-q,b=d1-1-u1-tr[1]-q;
    if(a<0||a>6||b<0||b>6)continue;
    for(int p=0;p<=3;++p)for(int r=0;r<=3;++r)for(int s=0;s<=3;++s){
     int l=a-p,m=b-r;if(l<0||l>3||m<0||m>3)continue;
     int v2=d2-1-tr[2]-p-r-s,v3=d3-1-tr[3]-l-m-s;
     if(v2<0||v2>10||v3<0||v3>10)continue;
     int g=55-(u0+u1+v2+v3)-(q+a+b+s)-t;
     if(g<0||g>20)continue;
     int U[4]{u0,u1,v2,v3},pairDeg[4]{q+a,q+b,p+r+s,l+m+s};bool ok=true;
     for(int i=0;i<4;++i)if(U[i]==10&&pairDeg[i]>6)ok=false;
     if(!ok)continue;++pre;
     for(int i=0;i<4;++i){
      int sum=2*g;for(int j=0;j<4;++j)if(i!=j)sum+=U[j];
      if(sum>61)ok=false;
      for(int j=0;j<4;++j)if(i!=j&&((U[i]>=9&&U[j]>=9)||(U[i]==10&&U[j]>=8)))ok=false;
     }
     if(ok)++final;
    }
   }
  }
  cout<<d0<<"+"<<d1<<" unconstrained rows "<<pre<<" remaining "<<final<<'\n';assert(!final);
 }
}
