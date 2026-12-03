// Compare coordinate subsets literally and identify pair graphs by vertex/edge component counts.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <queue>
#include <sstream>
#include <tuple>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 if(argc!=3)return 2;ifstream in(argv[1]);ofstream out(argv[2]);if(!in||!out)return 3;
 map<vector<int>,int> labels;map<tuple<int,int,vector<int>>,int> maxw;string line;
 while(getline(in,line)){
  istringstream z(line);int d;unsigned m;z>>d;vector<unsigned> K;unsigned U=0;
  array<int,24> freq{};array<array<int,24>,24> paircount{};
  while(z>>m){
   K.push_back(m);U|=m;
   for(int a=0;a<24;++a)if(m>>a&1){
    ++freq[a];for(int b=a+1;b<24;++b)if(m>>b&1)++paircount[a][b];
   }
  }
  int W=6*d*d;
  for(int a=0;a<24;++a){W-=3*freq[a]*freq[a];for(int b=a+1;b<24;++b)W+=2*paircount[a][b]*paircount[a][b];}
  array<int,24> ids{};for(int a=0;a<int(bit_width(U));++a)if(freq[a]){
   array<vector<int>,24> nbs;
   for(unsigned e:K)if(e>>a&1){unsigned t=e^(1u<<a);int h=countr_zero(t),j=bit_width(t)-1;nbs[h].push_back(j);nbs[j].push_back(h);}
   vector<int> sig;array<bool,24> used{};
   for(int h=0;h<24;++h)if(!used[h]&&!nbs[h].empty()){
    int sz=0,twice_edges=0;queue<int> todo;todo.push(h);used[h]=true;
    while(!todo.empty()){
     int v=todo.front();todo.pop();++sz;twice_edges+=nbs[v].size();
     for(int w:nbs[v])if(!used[w]){used[w]=true;todo.push(w);}
    }
    assert(twice_edges==2*sz||twice_edges==2*sz-2);
    sig.push_back(2*sz+(twice_edges==2*sz));
   }
   sort(sig.begin(),sig.end());ids[a]=labels.try_emplace(sig,labels.size()).first->second;
  }
  auto update=[&](int shore,unsigned T){
   vector<int> types;for(unsigned x=T;x;x&=x-1)types.push_back(ids[countr_zero(x)]);
   sort(types.begin(),types.end());auto key=make_tuple(shore,d,types);maxw[key]=max(maxw[key],W);
  };
  update(1,U);
  if(d>12)continue;
  for(unsigned T=U;T;T=(T-1)&U){
   bool ok=true;for(unsigned e:K){unsigned x=e&T;if(!x||(x&(x-1))){ok=false;break;}}
   if(ok)update(0,T);
  }
 }
 for(auto& [key,W]:maxw){
  const auto& [shore,d,types]=key;out<<shore<<' '<<d<<' '<<W;
  for(int x:types)out<<' '<<x;out<<'\n';
 }
 cout<<labels.size()<<' '<<maxw.size()<<'\n';
}
