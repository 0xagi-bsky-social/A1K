#pragma once
#include <algorithm>
#include <array>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <map>
#include <vector>
using Mask=unsigned;
struct ShoreEnvironment {
 static constexpr int Count=2380;
 using Set=std::bitset<Count>;
 const std::vector<Mask>& exterior;
 const std::vector<Mask>& star;
 Mask root;
 int hidden;
 int mate_degree=0;
 bool packing=false;
 bool exact_graph=false;
 Mask marked_mate=0;
 bool local_degrees=false;
 std::array<int,18> site_ceiling{};
 std::map<std::pair<Mask,Mask>,Set> traces;
 std::map<Mask,Set> allowed_one;
 Set baseline;
 explicit ShoreEnvironment(const std::vector<Mask>& ext,const std::vector<Mask>& fs,Mask r,int hidden_room=0):exterior(ext),star(fs),root(r),hidden(hidden_room){
  if(ext.size()!=Count)throw 1;
  baseline.set();
  baseline &= ~trace(r,0); baseline &= ~trace(r,r);
  for(Mask z:fs)baseline&=~trace(z|r,z&r);
 }
 const Set& trace(Mask b,Mask t){
  auto key=std::make_pair(b,t);auto j=traces.find(key);if(j!=traces.end())return j->second;
  Set s;for(int i=0;i<Count;i++)if((exterior[i]&b)==t)s.set(i);
  return traces.emplace(key,s).first->second;
 }
 const Set& one(Mask y){
  auto j=allowed_one.find(y);if(j!=allowed_one.end())return j->second;
  Set s=baseline; s&=~trace(root|y,root&y);
  for(Mask z:star)s&=~trace(z|y,z&y);
  return allowed_one.emplace(y,s).first->second;
 }
 // A triangle in the disjointness graph is an empty-kernel sunflower.
 // All disjoint neighbors of any member are therefore pairwise intersecting.
 // Partition them into classes of mutually incompatible candidates; each
 // class contributes at most one true member. Stop when the upper is useless.
 int pack_upper(const Set& domain,int wanted,const std::vector<Mask>& known,bool common_neighbor=true)const{
  if(wanted<=0)return 0;
  const int n=domain.count();if(!packing||n>3*wanted)return std::min(n,wanted);
  std::vector<std::vector<Mask>> groups;
  for(auto i=domain._Find_first();i<Count;i=domain._Find_next(i)){
   Mask x=exterior[i];bool placed=false;
   for(auto& group:groups){
    bool incompatible=true;
    for(Mask y:group){
     Mask z=x&y;if(!z&&common_neighbor)continue;
     bool bad=false;for(Mask a:known)if((x&a)==z&&(y&a)==z){bad=true;break;}
     if(!bad){incompatible=false;break;}
    }
    if(incompatible){group.push_back(x);placed=true;break;}
   }
   if(!placed){groups.push_back({x});if((int)groups.size()>=wanted)return wanted;}
  }
  return groups.size();
 }
 int crossing_floor(const std::vector<Mask>& known)const{
  Mask s=0;for(Mask a:known)if(!(a&root))s|=a;
  const int g=std::popcount(s);
  if(g>=14)return 291;
  if(g==13)return mate_degree?284:281;
  if(g==12)return mate_degree?279:276;
  return 274;
 }
 int local_floor(Mask a,const std::vector<Mask>& known)const{
  if(!local_degrees)return 13;
  int total=0,t=0,bonus=0;
  for(Mask b:known)t+=std::popcount(a&b)==3;
  for(Mask x=a;x;x&=x-1){
   Mask bit=x&-x;int j=std::countr_zero(bit),seen=0,sing=0;
   for(Mask b:known){seen+=bool(b&bit);sing+=(a&b)==bit;}
   int d=site_ceiling[j],s=std::min(8,sing+d-seen);
   total+=std::min(23,d+s);bonus|=(d+s>=24);
  }
  // Sum of degree plus singleton count at all four sites is 116−2D+T.
  // Any possible contribution over 23 is a unique degree-sixteen site.
  return std::max(13,(116+t-total-bonus+1)/2);
 }
 bool can_complete_pool(const Set& pool,int need,const std::vector<Mask>& fixed,bool same_neighbor)const{
  const int n=pool.count();if(n<need)return false;
  if(!exact_graph||need<5||n>63||n>need+20)return true;
  using Word=uint64_t;std::vector<Mask> x;for(auto j=pool._Find_first();j<Count;j=pool._Find_next(j))x.push_back(exterior[j]);
  std::vector<Word> adj(n);std::vector<int> chosen;
  for(int j=0;j<n;j++)for(int i=0;i<j;i++){
   auto z=x[i]&x[j];if(!z&&same_neighbor)continue;
   bool allowed=true;for(Mask a:fixed)if((a&x[i])==z&&(a&x[j])==z){allowed=false;break;}
   if(allowed){adj[i]|=Word(1)<<j;adj[j]|=Word(1)<<i;}
  }
  int nodes=0;
  auto dfs=[&](auto&& self,Word P,int rem)->bool{
   if(!rem)return true;if(std::popcount(P)<rem)return false;
   // Exceeding this subtest allowance throws away the cut.
   if(++nodes>600)return true;
   int order[64],color[64],cnt=0,cols=0;Word unseen=P;
   while(unseen){++cols;Word free=unseen;while(free){int i=std::countr_zero(free);Word bit=Word(1)<<i;unseen^=bit;free^=bit;free&=~adj[i];order[cnt]=i;color[cnt++]=cols;}}
   for(int j=cnt-1;j>=0;j--){
    if(color[j]<rem)return false;
    int i=order[j];Word bit=Word(1)<<i;Word next=P&adj[i];P^=bit;
    for(int z:chosen){Mask shared=x[i]&x[z];for(Word a=next;a;a&=a-1){int q=std::countr_zero(a);
     if((x[q]&x[i])==shared&&(x[q]&x[z])==shared)next&=~(Word(1)<<q);}}
    chosen.push_back(i);bool ok=self(self,next,rem-1);chosen.pop_back();if(ok)return true;
   }
   return false;
  };
  return dfs(dfs,(Word(1)<<n)-1,need);
 }
 int prefix(const std::vector<Mask>& Y,const std::vector<Mask>& future,int remaining,int k,int cover=0){
  Set feasible=baseline,witness;
  for(Mask z:star)if(!(z&root))witness|=trace(z,0);
  for(Mask y:Y){feasible&=one(y);witness|=trace(y,0);}
  for(Mask y:future)witness|=trace(y,0);
  feasible&=witness;
  for(size_t i=0;i<Y.size();i++)for(size_t j=0;j<i;j++)feasible&=~trace(Y[i]|Y[j],Y[i]&Y[j]);
  const int need=36-int(star.size())+k-hidden;
  if(int(feasible.count())<need)return 1;
  std::vector<Mask> known{root};
  for(Mask a:star)known.push_back(a|(1u<<17));
  known.insert(known.end(),Y.begin(),Y.end());
  if(packing&&Y.size()>=3&&int(feasible.count())<=need+22&&pack_upper(feasible,need,known,false)<need)return 9;
  if(Y.size()>=4&&int(feasible.count())<=need+15&&!can_complete_pool(feasible,need,known,false))return 10;
  if(cover){
   std::array<int,17> room{};
   for(int i=0;i<17;i++){int degree=0;for(Mask a:known)degree+=bool(a&(1u<<i));room[i]=(star.size()==16?15:16)-degree;}
   for(Mask a:known){
    Mask domain=a&~(1u<<17);std::array<unsigned,4> coordinates{};int n=0;
    for(int i=0;i<17;i++)if(domain&(1u<<i))coordinates[n++]=i;
    std::array<int,16> cells{},limits{},points{};std::array<Mask,16> real{};
    for(int mask=1;mask<(1<<n);mask++){int b=std::countr_zero((unsigned)mask);real[mask]=real[mask^(1<<b)]|(1u<<coordinates[b]);points[mask]=points[mask^(1<<b)]+room[coordinates[b]];}
    int bound=0;
    for(int mask=0;mask<(1<<n);mask++){
     Mask t=real[mask];if(t==a)continue;int prev=0;for(Mask b:known)prev+=b!=a&&(a&b)==t;
     int ceiling[]={20,8,3,1};cells[mask]=std::min(ceiling[std::popcount(t)]-prev,int((feasible&trace(domain,t)).count()));bound+=cells[mask];
    }
    if(bound<need)return 4;
    limits=cells;for(int b=0;b<n;b++)for(int m=0;m<(1<<n);m++)if(m&(1<<b))limits[m]+=limits[m^(1<<b)];
    for(int mask=1;mask<(1<<n);mask++)if(points[mask]+limits[((1<<n)-1)^mask]<need)return 4;
   }
  }
  bool found_mate=!mate_degree;int cross=20*remaining;
  for(Mask a:known){
   int past=0;for(Mask b:known)past+=!(a&b);
   const bool shore=!(a&root);
   int may=0;
   if(!shore)for(Mask b:future)may+=!(a&b);
   int credit=past+std::min(remaining,may)+(a!=root && !(a&(1u<<17))?hidden:0);
   auto free=feasible&trace(a&~(1u<<17),0);
   int minimum=local_floor(a,known);
   if(credit+int(free.count())<minimum)return 2;
   if(shore){
    int u=std::min(20,credit+int(free.count()));
    if(packing&&(Y.size()>=5||remaining<=3))u=credit+pack_upper(free,20-credit,known);
    if(u<minimum)return 6;
    cross+=u;if(u>=mate_degree&&(!marked_mate||a==marked_mate)
      &&(!marked_mate||can_complete_pool(free,mate_degree-credit,known,true)))found_mate=true;
   }
  }
  if(packing&&cross<crossing_floor(known))return 8;
  if(!found_mate){
   for(Mask a:future){if(marked_mate&&a!=marked_mate)continue;int old=hidden;for(Mask z:known)old+=!(a&z);
    auto free=feasible&trace(a,0);if(old+pack_upper(free,mate_degree-old,known)>=mate_degree){found_mate=true;break;}}
   if(!found_mate)return 7;
  }
  return 0;
 }
 // Upper-count possible rows meeting the twenty-root. Disjoint fresh rows
 // are already entirely represented in the supplied complete shore.
 int good(const std::vector<Mask>& Y,int grade=0){
  Set potential=baseline,witness;
  for(Mask z:star)if(!(z&root))witness|=trace(z,0);
  for(Mask y:Y){potential&=one(y);witness|=trace(y,0);}
  potential&=witness;
  for(size_t i=0;i<Y.size();i++)for(size_t j=0;j<i;j++)potential&=~trace(Y[i]|Y[j],Y[i]&Y[j]);
  std::vector<Mask> fixed{root};
  for(Mask a:star)fixed.push_back(a|(1u<<17));
  fixed.insert(fixed.end(),Y.begin(),Y.end());
  if(fixed.size()+potential.count()+hidden<57)return 1;
  const int need=57-int(fixed.size())-hidden;
  if(packing&&pack_upper(potential,need,fixed,false)<need)return 9;
  if(!can_complete_pool(potential,need,fixed,false))return 10;
  bool found_mate=!mate_degree;int cross=0;
  for(Mask a:fixed){
   int past=0;for(Mask b:fixed)past+=!(a&b);
   int credit=past+(a!=root && !(a&(1u<<17))?hidden:0);
   auto free=potential&trace(a&~(1u<<17),0);
   int minimum=local_floor(a,fixed);if(credit+int(free.count())<minimum)return 2;
   if(!(a&root)){
    int u=credit+pack_upper(free,20-credit,fixed);
    if(u<minimum)return 6;cross+=u;if(u>=mate_degree&&(!marked_mate||a==marked_mate)
      &&(!marked_mate||can_complete_pool(free,mate_degree-credit,fixed,true)))found_mate=true;
   }
  }
  if(packing&&cross<crossing_floor(fixed))return 8;
  if(!found_mate)return 7;
  for(int i=0;i<17;i++){Mask q=1u<<i;int seen=0;for(Mask a:fixed)seen+=bool(a&q);if(seen&&seen+hidden+int((potential&trace(q,q)).count())<6)return 3;}
  if(grade){
   std::vector<std::pair<Set,int>> ceilings;
   auto add=[&](const Set& board,int cap){Set b=board&potential;if(int(b.count())>cap)ceilings.emplace_back(b,cap);};
   for(int j=0;j<17;j++){
    Mask u=1u<<j;int old=0;for(Mask a:fixed)old+=bool(a&u);
    add(trace(u,u),(star.size()==16?15:16)-old);
    for(int i=0;i<j;i++){
     Mask v=u|(1u<<i);int count=0;for(Mask a:fixed)count+=(a&v)==v;
     add(trace(v,v),6-count);
    }
   }
   for(Mask a:fixed){
    auto outside=a&~(1u<<17);Set multi;
    for(Mask t=outside;;t=(t-1)&outside){
     if(t!=a){
      int cnt=0;for(Mask b:fixed)cnt+=b!=a&&(a&b)==t;
      int cap[]={20,8,3,1};add(trace(outside,t),cap[std::popcount(t)]-cnt);
     }
     if(std::popcount(t)>=2)multi|=trace(outside,t);
     if(!t)break;
    }
    int multi0=0;for(Mask b:fixed)multi0+=std::popcount(a&b)>=2;
    add(multi,14-multi0);
   }
   if(grade>=2){
    std::vector<Mask> shore=Y;for(Mask a:star)if(!(a&root))shore.push_back(a|(1u<<17));
    Mask S=0;for(Mask a:shore)S|=a;
    // A fresh row missing a subshore shares all its disjoint neighbors.
    for(int i=-1;i<(int)shore.size();i++)for(int j=-1;j<i||j==-1;j++){
     Mask u=0;for(int h=0;h<(int)shore.size();h++)if(h!=i&&h!=j)u|=shore[h];
     int past=0;for(Mask z:fixed)past+=!(z&u);
     int common=i>=0&&j>=0?5:4;
     if(exact_graph&&i<0&&j<0)common=2;
     add(trace(u&~(1u<<17),0),common-past);
    }
    Mask exterior=((1u<<17)-1)&~S;std::vector<Mask> triples;
    for(Mask a=exterior;a;a=(a-1)&exterior)if(std::popcount(a)==3)triples.push_back(a);
    for(size_t i=0;i<triples.size();i++)for(size_t j=0;j<i;j++)if(!(triples[i]&triples[j])){
     int past=0;for(Mask a:fixed)past+=(a&exterior)==triples[i]||(a&exterior)==triples[j];
     add(trace(exterior,triples[i])|trace(exterior,triples[j]),2-past);
    }
   }
   auto ceiling=[&](Set Q,int threshold){
    int used=0;
    for(int step=0;step<20;step++){
     int safe=used+int(Q.count());if(safe<threshold)return safe;
     int gain=0,index=0;
     for(int i=0;i<int(ceilings.size());i++){auto &z=ceilings[i];int g=int((Q&z.first).count())-z.second;if(g>gain){gain=g;index=i;}}
     if(!gain)return safe;
     used+=ceilings[index].second;Q&=~ceilings[index].first;
    }
    return used+int(Q.count());
   };
   if(ceiling(potential,57-int(fixed.size())-hidden)<57-int(fixed.size())-hidden)return 4;
   for(Mask a:fixed){
    int old=0;for(Mask b:fixed)old+=!(a&b);
    old+=(a!=root && !(a&(1u<<17))?hidden:0);
    if(old<13&&ceiling(potential&trace(a&~(1u<<17),0),13-old)<13-old)return 5;
   }
  }
  return 0;
 }
};
