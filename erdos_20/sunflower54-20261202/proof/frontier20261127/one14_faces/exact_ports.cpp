// Pair-graph conservation for the single-point side of (1,3)-partitioned four-sets.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Key=tuple<int,int,vector<int>,vector<int>>;
int main(int argc,char**argv){
 if(argc!=5)return 2;ofstream tf(argv[3]),of(argv[4]);ifstream f(argv[1]);ofstream out(argv[2]);if(!f||!out)return 3;
 map<vector<int>,int> graphid;map<array<int,3>,int> marked;map<array<int,4>,int> ttoken;map<array<int,2>,int> otoken;map<Key,int> best;string line;
 while(getline(f,line)){
  istringstream ss(line);int d;unsigned x;ss>>d;vector<unsigned> E;unsigned board=0;
  while(ss>>x){E.push_back(x);board|=x;}int span=bit_width(board);vector<unsigned> slots(span);vector<int> gs(span);vector<vector<int>> flags(d,vector<int>(span,-1));vector<int> B(d);int W=0;
  for(int i=0;i<d;++i)for(int j=0;j<d;++j)B[i]+=array<int,4>{6,3,2,3}[popcount(E[i]&E[j])];for(int v:B)W+=v;
  for(int s=0;s<span;++s){
   unsigned used=0;array<unsigned,24> adj{};
   for(int i=0;i<d;++i)if(E[i]>>s&1){
    slots[s]|=1u<<i;unsigned e=E[i]^(1u<<s);used|=e;
    int a=countr_zero(e),b=bit_width(e)-1;adj[a]|=1u<<b;adj[b]|=1u<<a;
   }
   vector<int> sig;
   while(used){
    unsigned comp=1u<<countr_zero(used),old=0;bool cycle=true;
    while(comp!=old){old=comp;for(unsigned m=old;m;m&=m-1){int a=countr_zero(m);comp|=adj[a];cycle&=popcount(adj[a])==2;}}
    used&=~comp;sig.push_back(2*popcount(comp)+cycle);
   }
   sort(sig.begin(),sig.end());gs[s]=graphid.try_emplace(sig,graphid.size()).first->second;
   for(int i=0;i<d;++i)if(E[i]>>s&1){
    unsigned e=E[i]^(1u<<s);int a=countr_zero(e),b=bit_width(e)-1;
    auto reachable=[&](int root){unsigned seen=1u<<root,old=0;while(seen!=old){old=seen;for(unsigned z=old;z;z&=z-1){int v=countr_zero(z);unsigned nb=adj[v];if(v==a)nb&=~(1u<<b);if(v==b)nb&=~(1u<<a);seen|=nb;}}return seen;};
    unsigned x=reachable(a),y=reachable(b);bool cycle=(x&y)!=0;
    array<int,3> edge={gs[s],2*popcount(x|y)+cycle,cycle?0:min(popcount(x),popcount(y))};
    flags[i][s]=marked.try_emplace(edge,marked.size()).first->second;
   }

  }
  auto add=[&](int side,unsigned marks){
   vector<int> colors;for(unsigned a=marks;a;a&=a-1)colors.push_back(gs[countr_zero(a)]);
   vector<int> tok;
   for(int i=0;i<d;++i){
    if(side){
     array<int,4> key{B[i]};int at=1;
     for(unsigned z=E[i];z;z&=z-1)key[at++]=flags[i][countr_zero(z)];sort(key.begin()+1,key.end());
     tok.push_back(ttoken.try_emplace(key,ttoken.size()).first->second);
    }else{
     unsigned z=E[i]&marks;assert(has_single_bit(z));array<int,2> key{B[i],flags[i][countr_zero(z)]};
     tok.push_back(otoken.try_emplace(key,otoken.size()).first->second);
    }
   }
   sort(tok.begin(),tok.end());sort(colors.begin(),colors.end());auto key=make_tuple(side,d,colors,tok);best[key]=max(best[key],W);
  };
  add(1,board);
  if(d>12)continue;
  const unsigned all=(1u<<d)-1;
  auto dfs=[&](auto&& self,unsigned left,unsigned marks)->void{
   if(!left){add(0,marks);return;}
   unsigned root=E[countr_zero(left)];
   for(unsigned a=root;a;a&=a-1){
    int v=countr_zero(a);unsigned covered=slots[v];
    if((covered&left)==covered)self(self,left^covered,marks|(1u<<v));
   }
  };
  dfs(dfs,all,0);
 }
 for(auto& [key,w]:best){
  auto &[side,d,colors,tok]=key;out<<side<<' '<<d<<' '<<w;
  out<<' '<<colors.size();for(int k:colors)out<<' '<<k;for(int k:tok)out<<' '<<k;out<<'\n';
 }
 for(auto [key,id]:ttoken){tf<<id;for(int x:key)tf<<' '<<x;tf<<'\n';}for(auto [key,id]:otoken){of<<id;for(int x:key)of<<' '<<x;of<<'\n';}
 cout<<"graph types "<<graphid.size()<<" patterns "<<best.size()<<'\n';
}
