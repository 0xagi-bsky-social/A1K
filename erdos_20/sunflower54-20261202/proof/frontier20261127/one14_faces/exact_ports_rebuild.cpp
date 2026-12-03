// Compare coordinate subsets literally and identify pair graphs by vertex/edge component counts.
#include <algorithm>
#include <numeric>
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
 if(argc!=5)return 2;ofstream tfile(argv[3]),ofile(argv[4]);ifstream in(argv[1]);ofstream out(argv[2]);if(!in||!out)return 3;
 map<vector<int>,int> labels;map<tuple<int,int,vector<int>,vector<int>>,int> maxw;map<array<int,3>,int> gids;map<array<int,4>,int> Ttok;map<array<int,2>,int> Otok;string line;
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
  vector<array<int,24>> flags(K.size());vector<int> Bs;
  for(unsigned e:K){int b=6*d;for(unsigned r=e;r;r&=r-1){int x=countr_zero(r);b-=3*freq[x];for(unsigned rest=r&(r-1);rest;rest&=rest-1)b+=2*paircount[x][countr_zero(rest)];}Bs.push_back(b);}
  assert(accumulate(Bs.begin(),Bs.end(),0)==W);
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
   for(int i=0;i<d;++i)if(K[i]&(1u<<a)){
    unsigned e=K[i]^(1u<<a);queue<int> q;array<int,24> dist;dist.fill(-1);
    for(unsigned r=e;r;r&=r-1){int v=countr_zero(r);q.push(v);dist[v]=0;}
    int cs=0,ends=0,nearest=25;
    while(!q.empty()){int v=q.front();q.pop();++cs;if(nbs[v].size()==1){++ends;nearest=min(nearest,dist[v]);}
     for(int y:nbs[v])if(dist[y]==-1){dist[y]=dist[v]+1;q.push(y);}
    }
    assert(ends==0||ends==2);array<int,3> key{ids[a],2*cs+(ends==0),ends?nearest+1:0};
    flags[i][a]=gids.try_emplace(key,gids.size()).first->second;
   }

  }
  auto update=[&](int shore,unsigned T){
   vector<int> types;for(unsigned x=T;x;x&=x-1)types.push_back(ids[countr_zero(x)]);
   sort(types.begin(),types.end());vector<int> toks;
   for(int i=0;i<d;++i){
    if(shore){array<int,4> v{Bs[i]};int j=1;for(unsigned x=K[i];x;x&=x-1)v[j++]=flags[i][countr_zero(x)];sort(v.begin()+1,v.end());toks.push_back(Ttok.try_emplace(v,Ttok.size()).first->second);}
    else{unsigned x=K[i]&T;assert(has_single_bit(x));array<int,2> v{Bs[i],flags[i][countr_zero(x)]};toks.push_back(Otok.try_emplace(v,Otok.size()).first->second);}
   }
   sort(toks.begin(),toks.end());auto key=make_tuple(shore,d,types,toks);maxw[key]=max(maxw[key],W);
  };
  update(1,U);
  if(d>12)continue;
  for(unsigned T=U;T;T=(T-1)&U){
   bool ok=true;for(unsigned e:K){unsigned x=e&T;if(!x||(x&(x-1))){ok=false;break;}}
   if(ok)update(0,T);
  }
 }
 for(auto& [key,W]:maxw){
  const auto& [shore,d,types,toks]=key;out<<shore<<' '<<d<<' '<<W;
  out<<' '<<types.size();for(int x:types)out<<' '<<x;for(int x:toks)out<<' '<<x;out<<'\n';
 }
 for(auto [k,id]:Ttok){tfile<<id;for(int x:k)tfile<<' '<<x;tfile<<'\n';}for(auto [k,id]:Otok){ofile<<id;for(int x:k)ofile<<' '<<x;ofile<<'\n';}
 cout<<labels.size()<<' '<<maxw.size()<<'\n';
}
