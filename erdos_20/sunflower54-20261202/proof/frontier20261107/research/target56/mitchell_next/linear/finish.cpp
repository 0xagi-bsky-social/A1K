// Exhaust a large point star and test its ambient columns. Complete searches
// report tested neighborhoods; bounded cutoffs are explicitly marked.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using M=unsigned;using std::vector;
struct Bits{
 std::array<uint64_t,7>b{};
 void set(int i){b[i>>6]|=1ull<<(i%64);}
 void drop(int i){b[i>>6]&=~(1ull<<(i%64));}
 bool has(int i)const{return b[i>>6]>>(i%64)&1;}
 int count()const{int n=0;for(auto w:b)n+=std::popcount(w);return n;}
 bool any()const{for(auto w:b)if(w)return true;return false;}
 int first()const{for(int i=0;i<7;++i)if(b[i])return 64*i+std::countr_zero(b[i]);return -1;}
 void keep(const Bits&o){for(int i=0;i<7;++i)b[i]&=o.b[i];}
 void remove(const Bits&o){for(int i=0;i<7;++i)b[i]&=~o.b[i];}
};
bool flower(M a,M b,M c){return (a&b)==(a&c)&&(a&b)==(b&c);}
struct Engine{
 int n,goal,p;vector<M> H,rs;
 vector<vector<Bits>> ban;vector<Bits> adj;Bits hasp;
 uint64_t nodes=0,leaves=0,survive=0,maxnodes=0,terminal=0;bool timeout=false;int peak=0;
 void init(){
  M bit=1u<<p;
  for(M x=0;x<(1u<<n);++x)if(std::popcount(x)==4&&std::find(H.begin(),H.end(),x)==H.end()){
   bool ok=true;for(int i=0;ok&&i<(int)H.size();++i)for(int j=0;j<i;++j)if(flower(x,H[i],H[j])){ok=false;break;}if(ok)rs.push_back(x);
  }
  std::stable_sort(rs.begin(),rs.end(),[&](M a,M b){return bool(a&bit)>bool(b&bit);});
  if(rs.size()>448)throw 1;
  int L=rs.size();adj.resize(L);ban.resize(L);
  for(int i=0;i<L;++i){if(rs[i]&bit)hasp.set(i);ban[i].resize(L);}
  for(int i=0;i<L;++i)for(int j=0;j<i;++j){
   bool ok=true;for(M r:H)if(flower(rs[i],rs[j],r)){ok=false;break;}
   if(ok){adj[i].set(j);adj[j].set(i);}
  }
  for(int i=0;i<L;++i)for(int j=0;j<L;++j)if(j!=i){
   M u=rs[i]|rs[j],c=rs[i]&rs[j];
   for(int k=0;k<L;++k)if(k!=i&&k!=j&&(rs[k]&u)==c)ban[i][j].set(k);
  }
 }
 int color(Bits pool,const vector<Bits>&a,int need){
  int used=0;
  while(pool.any()&&used<need){
   ++used;Bits part=pool;
   while(part.any()){int i=part.first();part.drop(i);pool.drop(i);part.remove(a[i]);}
  }return used;
 }
 bool large_independent(const vector<M>&f){
   if(f.size()<9)return false;
   std::array<unsigned,17> nb{};
   for(int i=0;i<(int)f.size();++i)for(int j=0;j<i;++j)if(!(f[i]&f[j]))nb[i]|=1u<<j,nb[j]|=1u<<i;
   auto visit=[&](auto&& self,unsigned s)->bool{
    if(std::popcount(s)<9)return false;
    for(unsigned m=s;m;m&=m-1){int i=std::countr_zero(m);if(unsigned w=nb[i]&s)return self(self,s^(1u<<i))||self(self,s^(w&-w));}
    return true;
   };return visit(visit,(1u<<f.size())-1);
 }
 bool extend(Bits av,const vector<Bits>&a,int need,int quota){
  ++terminal;
  if(!need)return true;
  if(av.count()<need)return false;
  vector<int> order,ub;Bits pool=av;int colors=0;
  while(pool.any()){
    ++colors;Bits part=pool;
    while(part.any()){int x=part.first();part.drop(x);pool.drop(x);part.remove(a[x]);order.push_back(x);ub.push_back(colors);}
  }
  for(int i=(int)order.size()-1;i>=0;--i){
   if(ub[i]<need)return false;
   int x=order[i];av.drop(x);int q=quota-(int)hasp.has(x);if(q<0)continue;
   Bits possible=av;possible.keep(a[x]);if(!q)possible.remove(hasp);
   if(possible.count()+1<need)continue;
   vector<Bits> next=a;
   for(Bits b=possible;b.any();){int j=b.first();b.drop(j);next[j].remove(ban[x][j]);}
   if(extend(possible,next,need-1,q))return true;
  }
  return false;
 }
 void search(Bits possible,Bits available,vector<M>& f,vector<int>& marked,const vector<Bits>&a){
  if(++nodes>maxnodes){timeout=true;return;}
  int need=goal-(int)f.size(),known=H.size()+marked.size();
  if(known+available.count()<57||possible.count()<need)return;
  if(need==0){
    ++leaves;
    // The remaining incidence through the center is at most 16-goal.
    Bits rest=available;rest.remove(hasp);
    int up=known+16-goal+color(rest,a,57-known);
    peak=std::max(peak,up);
    if(up>=57&&extend(available,a,57-known,16-goal)){++survive;if(survive<=2){std::cerr<<"sample "<<p<<" "<<goal;for(int j:marked)std::cerr<<" "<<rs[j];std::cerr<<"\n";}}
    return;
  }
  vector<int> order,ub;Bits work=possible;int colors=0;
  while(work.any()){
    ++colors;Bits part=work;
    while(part.any()){int x=part.first();part.drop(x);work.drop(x);part.remove(a[x]);order.push_back(x);ub.push_back(colors);}
  }
  for(int i=(int)order.size()-1;i>=0;--i){
    if(ub[i]<need)return;
    int x=order[i];possible.drop(x);f.push_back(rs[x]^(1u<<p));marked.push_back(x);
    if(!large_independent(f)){
      Bits av=available;av.keep(a[x]);Bits ps=possible;ps.keep(av);
      if(known+1+av.count()>=57 && ps.count()>=need-1){
       vector<Bits> next=a;
       for(Bits b=av;b.any();){int j=b.first();b.drop(j);next[j].remove(ban[x][j]);}
       search(ps,av,f,marked,next);
      }
    }
    f.pop_back();marked.pop_back();if(timeout)return;
  }
 }
 void run(){
  init();Bits all;for(int i=0;i<(int)rs.size();++i)all.set(i);
  vector<M> f;vector<int> marked;for(M r:H)if(r&(1u<<p))f.push_back(r^(1u<<p));
  search(hasp,all,f,marked,adj);
 }
};
int main(){int id,n,p,goal;uint64_t budget;while(std::cin>>id>>n>>p>>goal>>budget){
 Engine s;s.n=n;s.p=p;s.goal=goal;s.maxnodes=budget;for(int j=0;j<8;++j){M x;std::cin>>x;s.H.push_back(x);}
 s.run();std::cout<<id<<" "<<n<<" "<<p<<" "<<goal<<" "<<s.nodes<<" "<<s.leaves<<" "<<s.survive<<" "<<s.timeout<<" "<<s.peak<<" "<<s.terminal<<std::endl;
}}
