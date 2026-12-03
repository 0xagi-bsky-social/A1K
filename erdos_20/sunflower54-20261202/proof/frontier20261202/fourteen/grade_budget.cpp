// Test a fixed physical degree spectrum and even graph deficit against whole-row and star incidences.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Hist=array<int,6>;
struct Star{int degree,weight;array<int,14> tokens;};
struct Row{int deficit;array<int,4> tokens;Hist hist;};
struct Budget{int n;vector<Star> stars;vector<Row> rows;
 void load(const char* name){
  ifstream f(name,ios::binary);assert(f);array<uint32_t,3> head;f.read((char*)head.data(),12);n=head[0];
  for(unsigned j=0;j<head[2];j++){array<uint16_t,16> a;f.read((char*)a.data(),32);Star x{a[0],a[1]};copy(a.begin()+2,a.end(),x.tokens.begin());stars.push_back(x);}
  for(unsigned j=0;j<head[1];j++){array<uint16_t,11>a;f.read((char*)a.data(),22);Row r{a[0]};copy(a.begin()+1,a.begin()+5,r.tokens.begin());copy(a.begin()+5,a.end(),r.hist.begin());rows.push_back(r);}
  assert(f&&f.peek()==EOF);
 }
 bool possible(Hist h,int D,int minDelta){
  const int W=11880+6*D;
  // If no two full rows are disjoint then there are at most twenty full rows.
  // The older low-row theorem requires at least one member with deficit >= 2.
  const bool separate=minDelta==0;
  const int extra=separate?D-35:D-55*minDelta;
  if(extra<0 || (separate && extra==0))return false;
  vector<const Star*> s;vector<const Row*> r;
  for(auto &x:stars)if(h[x.degree-9])s.push_back(&x);
  for(auto &y:rows)if(y.deficit>=minDelta && y.deficit<=extra+max(1,minDelta)&&equal(h.begin(),h.end(),y.hist.begin(),greater_equal<int>()))r.push_back(&y);
  while(!r.empty()&&!s.empty()){
   auto before=s.size()+r.size();
   Hist best;best.fill(-99999);
   for(auto x:s)best[x->degree-9]=max(best[x->degree-9],x->weight);
   int wtotal=0;for(int j=0;j<6;j++)wtotal+=h[j]*best[j];
   if(wtotal<W)return false;
   erase_if(s,[&](auto x){return wtotal-best[x->degree-9]+x->weight<W;});
   vector<bool> live(n+1);for(auto x:s)for(int t:x->tokens)live[t]=true;
   erase_if(r,[&](auto y){for(int t:y->tokens)if(!live[t])return true;return false;});
   vector<int> delta(n+1,999),top(n+1,-999);delta[n]=top[n]=0;
   int high=0;for(auto y:r){high=max(high,y->deficit);for(int t:y->tokens){delta[t]=min(delta[t],y->deficit);top[t]=max(top[t],y->deficit);}}
   if(high<2)return false;
   // Per-star minimum and maximum of the globally counted row statistics, with multiplicity four.
   array<Hist,4> maxima,minima;for(auto &a:maxima)a.fill(-99999);for(auto &a:minima)a.fill(99999);
   auto score=[&](auto x){array<int,4> a{};for(int t:x->tokens){
      a[0]+=delta[t];a[1]+=top[t];a[2]+=max(0,delta[t]-max(minDelta,1));a[3]+=(t!=n&&top[t]==0);}
      return a;};
   erase_if(s,[&](auto x){auto a=score(x);return a[0]>D||a[2]>extra||(separate&&a[3]>20);});
   for(auto x:s){auto a=score(x);for(int j=0;j<4;j++){
        maxima[j][x->degree-9]=max(maxima[j][x->degree-9],a[j]);minima[j][x->degree-9]=min(minima[j][x->degree-9],a[j]);}}
   auto sum=[&](Hist a){int u=0;for(int i=0;i<6;i++)u+=a[i]*h[i];return u;};
   array<int,4> lo,hi;for(int j=0;j<4;j++){lo[j]=sum(minima[j]);hi[j]=sum(maxima[j]);}
   if(lo[0]>4*D||hi[1]<4*D||lo[2]>4*extra||(separate&&lo[3]>80))return false;
   erase_if(s,[&](auto x){auto a=score(x);int g=x->degree-9;
      return lo[0]-minima[0][g]+a[0]>4*D || hi[1]-maxima[1][g]+a[1]<4*D ||
          lo[2]-minima[2][g]+a[2]>4*extra || (separate&&lo[3]-minima[3][g]+a[3]>80);
   });
   if(before==s.size()+r.size())return true;
  }
  return false;
 }
};
int main(int argc,char**argv){assert(argc==4);Budget b;b.load(argv[1]);ifstream ps(argv[2]);assert(ps);
 Hist h;int M,old=-1;int minDelta=stoi(argv[3]);assert(minDelta==1||minDelta==2);while(ps>>h[0]>>h[1]>>h[2]>>h[3]>>h[4]>>h[5]>>M){
    int k=M;for(;k>=((55*minDelta+1)/2*2);k-=2)if(b.possible(h,k,minDelta))break;
    for(int x:h)cout<<x<<' ';cout<<M<<' '<<k<<'\n';
    if(old!=h[5]){cerr<<"h="<<h[5]<<endl;old=h[5];}
 }
}
