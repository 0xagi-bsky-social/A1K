// Align every admissible link at q against its entire prescribed pair graph with p.
// Output tuples with strongest weight for each actual tuple of oriented colors and row scores.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
struct Row{
 int mask,B,token;array<int,3> pts;array<array<int,3>,6> flags;
 array<int,2> colors(int p,int a,int b)const{
    auto v=pts;int k=0;
    do{if(v==array<int,3>{p,a,b})return {flags[k][1],flags[k][2]};k++;}while(next_permutation(v.begin(),v.end()));
    assert(false);return {};
 }
};
struct Role{
 vector<int> idx,vertices;vector<pair<int,int>> edges;
 auto key() const {return make_pair(vertices.size(),edges);}
};
struct Star{int d,i,W,n;vector<Row> rs;vector<Role> roles;};
Role role(const Star&H,int q){
 Role r;int mask=0;for(int j=0;j<H.d;j++)if(H.rs[j].mask&(1<<q)){r.idx.push_back(j);mask|=H.rs[j].mask^(1<<q);}
 for(int x=mask;x;x&=x-1)r.vertices.push_back(countr_zero(unsigned(x)));
 for(int j:r.idx){auto t=H.rs[j].mask^(1<<q);int a=lower_bound(r.vertices.begin(),r.vertices.end(),countr_zero(unsigned(t)))-r.vertices.begin();int b=lower_bound(r.vertices.begin(),r.vertices.end(),bit_width(unsigned(t))-1)-r.vertices.begin();r.edges.emplace_back(a,b);}
 return r;
}
using Mapping=vector<array<int,3>>;
vector<Mapping> matches(const Role&s,const Role&t){
 vector<Mapping>out;if(s.vertices.size()!=t.vertices.size()||s.edges.size()!=t.edges.size())return out;
 vector<int> map;for(int i=0;i<int(t.vertices.size());i++)map.push_back(i);
 do{
  Mapping assign;
  for(auto [a,b]:t.edges){
   auto ia=find(map.begin(),map.end(),a)-map.begin(),ib=find(map.begin(),map.end(),b)-map.begin();
   auto uv=make_pair(int(min(ia,ib)),int(max(ia,ib)));
   auto j=find(s.edges.begin(),s.edges.end(),uv);if(j==s.edges.end())break;
   assign.push_back({int(j-s.edges.begin()),int(ia),int(ib)});
  }
  if(assign.size()==t.edges.size())out.push_back(assign);
 }while(next_permutation(map.begin(),map.end()));
 return out;
}
int shape(const Role& role){
 int n=int(role.vertices.size());vector<unsigned> adj(n);
 for(auto [a,b]:role.edges){adj[a]|=1u<<b;adj[b]|=1u<<a;}
 unsigned pending=(1u<<n)-1;vector<int> comp;
 while(pending){unsigned seen=pending&-pending,front=seen;
  while(front){unsigned v=front&-front;front^=v;unsigned next=adj[countr_zero(v)]&~seen;front|=next;seen|=next;}
  int edges=0;for(unsigned rem=seen;rem;rem&=rem-1)edges+=popcount(adj[countr_zero(rem)]);
  int vertices=popcount(seen);comp.push_back(vertices*2+(edges==2*vertices));pending&=~seen;
 }
 sort(comp.begin(),comp.end());int code=0;for(int z:comp)code=16*code+z;return code;
}
int main(int argc,char**argv){
 #ifdef SECONDARY_PRICE
 if(argc!=7)return 2;int second=stoi(argv[6]);
#else
 if(argc!=6)return 2;
#endif
 ifstream file(argv[1]),inventory(argv[2]);int center=stoi(argv[3]),index=stoi(argv[4]);ofstream out(argv[5]);
 array<int,15> ns;for(int&x:ns)inventory>>x;assert(inventory&&file&&out);int others=-1;for(int x:ns)others+=x;
 map<vector<int>,int> names;vector<Star> stars;Star f,centerStar;while(file>>f.d>>f.i>>f.W>>f.n){
  f.rs.resize(f.d);for(auto&r:f.rs){file>>r.mask>>r.B;int k=0;for(int z=r.mask;z;z&=z-1)r.pts[k++]=countr_zero(unsigned(z));assert(k==3);for(auto&a:r.flags)for(auto&x:a)file>>x;}
  for(auto& r:f.rs){
   auto flags=r.flags;sort(flags.begin(),flags.end());auto end=unique(flags.begin(),flags.end());
   vector<int> key{f.d,r.B};for(auto k=flags.begin();k!=end;k++)for(int c:*k)key.push_back(c);
   auto[it,fresh]=names.try_emplace(key,names.size());r.token=it->second;
  }
  if(!ns[f.d]||f.n>others)continue;
  f.roles.clear();for(int q=0;q<f.n;q++)f.roles.push_back(role(f,q));if(f.n<others)f.roles.push_back(role(f,f.n));
  if(f.d==center&&f.i==index)centerStar=f;
  if(ns[f.d]>(f.d==center))stars.push_back(f);
 }
 assert(centerStar.d==center);const auto&H=centerStar;out<<center<<' '<<index<<' '<<H.W<<' '<<others<<'\n';
 for(auto&r:H.rs)out<<r.mask<<' '<<r.B<<'\n';
 for(int q=0;q<others;q++){
  auto target=role(H,q);map<decltype(target.key()),vector<Mapping>> cache;map<vector<int>,int> maximum;
  for(auto&other:stars)for(int p=0;p<int(other.roles.size());p++){
   const auto&src=other.roles[p];if(src.edges.size()!=target.edges.size()||src.vertices.size()!=target.vertices.size())continue;
   auto key=src.key();auto [it,fresh]=cache.try_emplace(key);if(fresh)it->second=matches(src,target);
   for(auto&bijection:it->second){
    vector<int> signature{other.d};
    for(auto[j,x,y]:bijection){const auto&r=other.rs[src.idx[j]];auto c=r.colors(p,src.vertices[x],src.vertices[y]);
      signature.insert(signature.end(),{r.B,c[0],c[1]});}
    #ifdef PRICED_EXTERIOR
    vector<int> exterior;for(auto& r:other.rs)if(!(r.mask&(1<<p)))exterior.push_back(r.token);
    sort(exterior.begin(),exterior.end());signature.insert(signature.end(),exterior.begin(),exterior.end());
#endif
    auto put=[&](const vector<int>& item){auto [slot,created]=maximum.try_emplace(item,other.W);if(!created)slot->second=max(slot->second,other.W);};
#ifdef SECONDARY_PRICE
    if(other.d==second){
     if(!src.edges.empty())continue;
     vector<int> shapes;for(int u=0;u<other.n;u++)if(u!=p)shapes.push_back(shape(other.roles[u]));
     while(int(shapes.size())<others-1)shapes.push_back(0);
     assert(int(shapes.size())==others-1);sort(shapes.begin(),shapes.end());
     signature.push_back(shapes.size());signature.insert(signature.end(),shapes.begin(),shapes.end());
     vector<int> tokens;for(auto&r:other.rs)tokens.push_back(r.token);sort(tokens.begin(),tokens.end());signature.insert(signature.end(),tokens.begin(),tokens.end());put(signature);
    }else{
     // Select the second mark, distinct from the first and absent from every p-row.
     for(int u=0;u<=other.n;u++){
      if(u==other.n){if(others-other.n-(p==other.n)<=0)continue;}else if(u==p)continue;
      bool clash=any_of(src.idx.begin(),src.idx.end(),[&](int j){return bool(other.rs[j].mask&(1<<u));});if(clash)continue;
      auto data=signature;data.push_back(1);data.push_back(u==other.n?0:shape(other.roles[u]));
      vector<int> marks;for(auto&r:other.rs)if(r.mask&(1u<<u))marks.push_back(r.token);
      sort(marks.begin(),marks.end());data.insert(data.end(),marks.begin(),marks.end());put(data);
     }
    }
#else
    put(signature);
#endif
   }
  }
  out<<q<<' '<<target.edges.size()<<' '<<maximum.size();for(int j:target.idx)out<<' '<<j;out<<'\n';
  for(auto&[signature,w]:maximum){out<<w;for(auto x:signature)out<<' '<<x;out<<'\n';}
 }
}
