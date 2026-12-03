// All projections on the six active shore sites of a complete point link meeting the product core.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;using M=unsigned;
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;bool rooted=argc==4;ifstream tr(argv[1]);int support,mark=stoi(argv[2]);tr>>support;M z;set<M>allowed;while(tr>>z)allowed.insert(z);
 M A=14,B=112,T=2|4|16|32;M own=(A>>mark&1)?A:B,opp=own==A?B:A;vector<M> peers,bside;for(int j=0;j<9;j++){if(j!=mark&&(own>>j&1))peers.push_back(1u<<j);if(opp>>j&1)bside.push_back(1u<<j);}if(peers.size()!=2||bside.size()!=3)return 3;
 set<vector<M>> out;string line;long long used=0;
 while(getline(cin,line)){
  stringstream ss(line);vector<M> F;M S=0;while(ss>>z){F.push_back(z);S|=z;}int n=bit_width(S);int deg[24]={};M pairs[24][24]={};
  for(M x:F)for(M aa=x;aa;aa&=aa-1){int i=countr_zero(aa);deg[i]++;for(M bb=x&((1u<<i)-1);bb;bb&=bb-1){int j=countr_zero(bb);pairs[i][j]|=x^(1u<<j)^(1u<<i);}}
  bool matched=false;for(int i=2;i<n;i++)if(deg[i]==4)for(int j=1;j<i;j++)if(deg[j]==4&&popcount(pairs[i][j])==2)for(int h=0;h<j;h++)if(deg[h]==4&&pairs[i][h]==pairs[i][j]&&pairs[j][h]==pairs[i][j]){
   M centers=1u<<i|1u<<j|1u<<h;M anchor=pairs[i][j];if(anchor&centers)continue;matched=true;
   vector<M> rest;for(M x:F)if(!(x&centers))rest.push_back(x);if(rest.size()+6!=F.size())return 4;
   int a=countr_zero(anchor),b=countr_zero(anchor&(anchor-1));vector<int> free;for(int q=0;q<n;q++)if(!((centers|anchor)>>q&1))free.push_back(q);
   for(int swap=0;swap<2;swap++){
    vector<M> image(n);image[a]=peers[swap];image[b]=peers[1-swap];
    auto go=[&](auto&&self,int slot,M taken)->void{
     if(slot==3){vector<M> sig,unused;int t=0;M active=centers|anchor|taken;
      for(M x:rest){M word=1u<<mark;for(M p=x;p;p&=p-1)word|=image[countr_zero(p)];if(popcount(word)==4){if(word!=T)return;t++;}else if(!allowed.count(word))return;else {sig.push_back(word);unused.push_back(x&~active);}}
      if(t!=bool((T>>mark)&1))return;
      if(!rooted){sort(sig.begin(),sig.end());out.insert(sig);return;}
      M available=0;for(M u:unused)available|=u;
      for(M W=available;;W=(W-1)&available){
       if(popcount(W)<=4){vector<M> g;bool covers=true;for(int i=0;i<int(sig.size());i++){int s=popcount(unused[i]&W);if(!s){covers=false;break;}g.push_back((sig[i]<<2)|s);}if(covers){sort(g.begin(),g.end());out.insert(g);}}
       if(!W)break;
      }return;
     }
     self(self,slot+1,taken);for(int x:free)if(!(taken>>x&1)){image[x]=bside[slot];self(self,slot+1,taken|1u<<x);image[x]=0;}
    };go(go,0,0);
   }
  }used+=matched;
 }
 for(auto&s:out){cout<<s.size();for(M v:s)cout<<' '<<v;cout<<'\n';}cerr<<"site "<<mark<<" containing required six-triple core "<<used<<" distinct exact projections "<<out.size()<<'\n';
}
