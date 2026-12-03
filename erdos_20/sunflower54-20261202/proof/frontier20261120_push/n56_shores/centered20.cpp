#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;
using Mask=unsigned;
constexpr int maxv=880;
using Set=bitset<maxv>;
bool flower(Mask a,Mask b,Mask c){return (a&b)==(a&c)&&(a&b)==(b&c);}
struct Job{
 vector<Mask> fixed,raw,chosen; vector<Set> adj;
 map<pair<Mask,Mask>,Set> bad;
 int need,limit,nodes=0;vector<Mask> answer;
 static constexpr Mask root=15u<<12;
 Job(vector<Mask> K,int N,int cap,int h):need(2*(N-20)-40-8),limit(cap){
  const vector<Mask> P{7,11,21,26,28,38,41,44,49,50};
  for(int i=0;i<int(P.size());i++){
   Mask x=P[i];fixed.push_back(x|(1u<<16));if(h==20||i)fixed.push_back((x<<6)|(1u<<16));
  }
  fixed.push_back(root);
  for(Mask x:K)fixed.push_back(x|(1u<<12));
  for(int r=12;r<16;r++)for(Mask t=0;t<(1u<<12);t++)if(popcount(t)==3){
   Mask x=t|(1u<<r);if(find(fixed.begin(),fixed.end(),x)!=fixed.end())continue;
   bool pass=true;for(int i=0;i<int(fixed.size())&&pass;i++)for(int j=0;j<i;j++)
     if(flower(fixed[i],fixed[j],x)){pass=false;break;}
   if(pass)raw.push_back(x);
  }
  int n=raw.size();adj.resize(n);
  for(int i=0;i<n;i++)for(int j=0;j<i;j++){
   if(any_of(fixed.begin(),fixed.end(),[&](Mask a){return flower(raw[i],raw[j],a);}))continue;
   adj[i].set(j);adj[j].set(i);
  }
 }
 const Set& conflicts(Mask a,Mask b){
  auto key=make_pair(a|b,a&b);auto it=bad.find(key);if(it!=bad.end())return it->second;
  Set T;for(int i=0;i<int(raw.size());i++)if((raw[i]&key.first)==key.second)T.set(i);
  return bad.emplace(key,T).first->second;
 }
 bool search(Set P,int left){
  if(!left){answer=chosen;return true;}
  if(int(P.count())<left)return false;
  if(++nodes>limit)return true;
  array<int,4> have{8,0,0,0},room{};
  for(Mask x:chosen)++have[countr_zero(x&root)-12];
  for(auto i=P._Find_first();i<maxv;i=P._Find_next(i))
    ++room[countr_zero(raw[i]&root)-12];
  int upper=0;for(int r=0;r<4;r++)upper+=min(10-have[r],room[r]);
  if(upper<left)return false;
  array<int,maxv> order,colors;int n=0,cc=0;Set rest=P;
  while(rest.any()){
   cc++;Set independent=rest;
   while(independent.any()){
    int i=independent._Find_first();order[n]=i;colors[n++]=cc;rest.reset(i);independent.reset(i);
    independent&=~adj[i];
   }
  }
  for(int z=n-1;z>=0;z--){
   if(colors[z]<left)return false;int i=order[z];Mask x=raw[i];Set next=P&adj[i];P.reset(i);
   int r=countr_zero(x&root)-12;if(have[r]>=10)continue;
   if(have[r]+1==10)for(auto j=next._Find_first();j<maxv;j=next._Find_next(j))
     if((raw[j]&root)==(x&root))next.reset(j);
   for(Mask y:chosen)next&=~conflicts(x,y);
   chosen.push_back(x);bool done=search(next,left-1);chosen.pop_back();if(done)return true;
  }
  return false;
 }
};
int main(int argc,char**argv){
 if(argc<4)return 2;ifstream f(argv[1]);int N=stoi(argv[2]),lim=stoi(argv[3]);string l;int i=-1;
 if(!f||N<55||N>56)return 3;
 while(getline(f,l)){
  i++;if(argc>4&&i<stoi(argv[4]))continue;if(argc>5&&i>=stoi(argv[5]))continue;
  stringstream in(l);vector<Mask>K;Mask x;while(in>>x)K.push_back(x);if(K.size()!=8)return 4;
  Job j(K,N,lim,argc>6?stoi(argv[6]):20);Set P;for(int z=0;z<int(j.raw.size());z++)P.set(z);
  j.search(P,j.need);cout<<i<<' '<<j.raw.size()<<' '<<j.nodes<<' '<<(j.nodes>lim)<<' '<<j.answer.size();
  for(Mask a:j.answer)cout<<' '<<a;cout<<endl;
 }
}
