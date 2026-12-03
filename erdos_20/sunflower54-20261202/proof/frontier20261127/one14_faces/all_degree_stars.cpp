// Exact assignment of all nonmaximum degrees in a complete link, matched to the necessary whole-row margins.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <unordered_set>
#include <vector>
using namespace std;using U=unsigned;
int grade(array<int,4>D){sort(D.begin(),D.end());int n=0;for(int i:D)n=7*n+i-8;return n;}
int main(int argc,char**argv){
 if(argc!=22)return 2;array<int,15>ns{};for(int i=4;i<22;++i)++ns[stoi(argv[i])];
 int k=ns[8]+ns[9],h=ns[14];array<int,15>cap{0,0,0,0,0,0,0,0,288,359,442,533,636,741,858};
 int gap=-12480;for(int d=8;d<=14;++d)gap+=ns[d]*cap[d];ifstream lines(argv[1]),rows(argv[2]);ofstream out(argv[3]);
 unordered_set<int>fit;int t;array<int,4> tt;while(rows>>tt[0]>>tt[1]>>tt[2]>>tt[3]){
  array<int,4>D;for(int i=0;i<4;++i)D[i]=tt[i]/32/100;int g=grade(D);for(int z:tt)fit.insert(z*2401+g);
 }
 string l;map<vector<int>,int>bank;array<long long,15> visits{},good{};
 while(getline(lines,l)){istringstream f(l);int d,m;f>>d;if(d<8||d>14||!ns[d])continue;vector<U>E;U board=0;while(f>>m){E.push_back(m);board|=m;}int n=bit_width(board);
  if(n>17||(d<=9&&n>18-k))continue;vector<int>B,C,S;vector<array<int,3>>sites;int W=0;
  for(U e:E){int b=0,c=-3,u=0;for(U v:E){int w=popcount(e&v);b+=array<int,4>{6,3,2,3}[w];c+=w;u+=!w;}array<int,3>ss;int i=0;for(U z=e;z;z&=z-1)ss[i++]=countr_zero(z);sites.push_back(ss);B.push_back(b);C.push_back(c);S.push_back(u);W+=b;}
  if(W<cap[d]-gap)continue;
  vector<int>gid(n);vector<U>inc(n);
  for(int a=0;a<n;++a){array<U,17>adj{};U use=0;for(int i=0;i<d;++i)if(E[i]>>a&1){U z=E[i]^(1u<<a);int x=countr_zero(z),y=bit_width(z)-1;adj[x]|=1u<<y;adj[y]|=1u<<x;use|=z;inc[a]|=1u<<i;}
   vector<int>cs;while(use){U part=use&-use,prev=0;while(prev!=part){prev=part;for(U z=prev;z;z&=z-1)part|=adj[countr_zero(z)];}
    bool cy=true;for(U z=part;z;z&=z-1)cy&=popcount(adj[countr_zero(z)])==2;cs.push_back(2*popcount(part)+cy);use&=~part;}
   sort(cs.begin(),cs.end());gid[a]=cs[0]+(cs.size()>1?32*cs[1]:0);
  }
  array<int,17> deg;deg.fill(14);array<int,15>remaining=ns;--remaining[d];
  vector<int>types;
  for(int z=8;z<14;++z)for(int i=0;i<remaining[z];++i)types.push_back(z);
  auto enumerate=[&](auto&&self,int j,int first,U lowRows)->void{
   if(j==(int)types.size()){
    ++visits[d];vector<int>key{d};
    for(int i=0;i<d;++i){auto s=sites[i];int x=deg[s[0]],y=deg[s[1]],z=deg[s[2]];
     int near=(d<=9||min({x,y,z})<=9);int tok=((100*d+B[i])*16+S[i])*2+near;int id=tok*2401+grade({d,x,y,z});if(!fit.count(id))return;key.push_back(id);
    }
    sort(key.begin()+1,key.end());vector<int>cs;for(int a=0;a<n;++a)if(d!=deg[a]){
     int x=min(d,deg[a]),y=max(d,deg[a]);int id=(7*(x-8)+y-8)*512+gid[a];cs.push_back(d<deg[a]?id:-id);
    }
    sort(cs.begin(),cs.end());key.insert(key.end(),cs.begin(),cs.end());bank[key]=max(bank[key],W);++good[d];return;
   }
   int x=types[j];int follow=(j+1<(int)types.size()&&types[j+1]==x);
   for(int a=first;a<17;++a)if(deg[a]==14){
    if(a<n&&((x<=9&&(d<=9||(lowRows&inc[a])))||(d==8&&x==10)||(d==10&&x==8)))continue;
    bool ok=true;if(a<n)for(U z=inc[a];z;z&=z-1){int i=countr_zero(z);auto s=sites[i];int sum=deg[s[0]]+deg[s[1]]+deg[s[2]]-14+x;
     if(C[i]>2*d+sum-54){ok=false;break;}
     if(x==10||x==8)for(int b:s)if(b!=a&&deg[b]+x==18&&(x==8||deg[b]==8))ok=false;
    }
    if(!ok)continue;deg[a]=x;self(self,j+1,follow?a+1:0,lowRows|((x<=9&&a<n)?inc[a]:0));deg[a]=14;
    if(a>=n)break; // all currently free unseen labels are interchangeable.
   }
  };
  enumerate(enumerate,0,0,0);
 }
 for(auto&[v,w]:bank){out<<v[0]<<' '<<w;for(int i=1;i<(int)v.size();++i)out<<' '<<v[i];out<<'\n';}cout<<"patterns "<<bank.size();for(int d=8;d<=14;++d)if(ns[d])cout<<" d"<<d<<'='<<good[d]<<'/'<<visits[d];cout<<'\n';
}
