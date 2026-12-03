// Twelve-link with a two-site cover: classify all enough intersecting completions, up to fresh names.
#include <algorithm>
#include <bit>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;using M=unsigned;
bool flower(M a,M b,M c){return (a&b)==(a&c)&&(a&b)==(b&c);}
int main(int argc,char**argv){
 if(argc!=3)return 2;int h=stoi(argv[2]),id=-1;string l;ifstream source(argv[1]);
 while(getline(source,l)){
  id++;stringstream ss(l);vector<M>L;M w,u=0;while(ss>>w){L.push_back(w);u|=w;}int n=bit_width(u);M p=1u<<n;
  vector<M>P,Q;for(int a=0;a<n;a++)for(int b=0;b<a;b++){M v=1u<<a|1u<<b;if(all_of(L.begin(),L.end(),[&](M z){return v&z;}))P.push_back(v);}if(P.empty())continue;if(P.size()!=1)return 3;M ab=P[0];
  vector<M>four,together;for(M z=0;z<=u;z++)if(popcount(z)==4&&all_of(L.begin(),L.end(),[&](M x){return z&x;})){if(!(z&ab))four.push_back(z);else if((z&ab)==ab)together.push_back(z);else return 4;}
  if(four.empty())continue;for(M &x:L)x|=p;
  auto ok=[&](M v){
   if(bit_width(v)>unsigned(h==20?16:26))return false;
   for(M x:Q){if(!(x&v))return false;for(M a:L)if(flower(v,x,a))return false;}
   for(int i=0;i<int(Q.size());i++)for(int j=0;j<i;j++)if(flower(v,Q[i],Q[j]))return false;
   for(M z=v;z;z&=z-1){M b=z&-z;int d=0;for(M x:L)d+=!!(b&x);for(M x:Q)d+=!!(b&x);if(d>=12)return false;}
   return true;};
  auto named=[&](auto&& self,int start)->void{
   int need=h-12-int(Q.size());if(!need){cout<<id<<' '<<n;for(M x:Q)cout<<' '<<x;cout<<'\n';return;}
   for(int i=start;i+need<=int(together.size());i++)if(ok(together[i])){Q.push_back(together[i]);self(self,i+1);Q.pop_back();}
  };
  auto half=[&](auto&&self,M inner,int used)->void{
   if(!inner||int(Q.size())==h-12){named(named,0);return;}
   M b=inner&-inner,t=ab|b;inner^=b;self(self,inner,used);
   for(int v=0;v<=used;v++){M x=t|(1u<<(n+1+v));if(!ok(x))continue;Q.push_back(x);int sz=max(used,v+1);self(self,inner,sz);
    for(int w=v+1;w<=sz&&int(Q.size())<h-12;w++){M y=t|(1u<<(n+1+w));if(!ok(y))continue;Q.push_back(y);self(self,inner,max(sz,w+1));Q.pop_back();}Q.pop_back();}
  };
  auto plain=[&](auto&&self,int start,M common)->void{
   if(int(Q.size())>=h-18)half(half,common,0);
   if(int(Q.size())==h-12)return;
   for(int i=start;i<int(four.size());i++)if(ok(four[i])){Q.push_back(four[i]);self(self,i+1,common&four[i]);Q.pop_back();}
  };plain(plain,0,u^ab);
 }
}
