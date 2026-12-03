// Integer domain consistency solver for exterior trace systems.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;using Mask=uint32_t;
int low(Mask m){return countr_zero(m);}int high(Mask m){return 31-countl_zero(m);}
Mask range(int lo,int hi){return lo>hi?0u:((1u<<(hi+1))-1)^((1u<<lo)-1);}
struct Cut{vector<int> I;int cost;};
struct Table{
 vector<int> I;
 vector<array<vector<uint64_t>,20>> support;
 int length=0;
 bool filter(vector<Mask>& D,bool& changed) const{
   if(!length)return false;
   vector<uint64_t> alive((length+63)/64,~uint64_t(0));
   if(length%64)alive.back()=(uint64_t(1)<<(length%64))-1;
   for(int i=0;i<int(I.size());i++){
     const Mask m=D[I[i]];bool any=false;
     for(int k=0;k<int(alive.size());k++)if(alive[k]){
       uint64_t avail=0;for(Mask a=m;a;a&=a-1)avail|=support[i][low(a)][k];
       alive[k]&=avail;any|=bool(alive[k]);
     }
     if(!any)return false;
   }
   for(int i=0;i<int(I.size());i++){
     if(popcount(D[I[i]])<=1)continue;Mask valid=0;
     for(Mask a=D[I[i]];a;a&=a-1){
       const auto& ls=support[i][low(a)];for(int k=0;k<int(alive.size());k++)if(alive[k]&ls[k]){valid|=(a&-a);break;}
     }
     if(D[I[i]]!=valid){D[I[i]]=valid;changed=true;}
   }
   return true;
 }
};
struct Run{int n=0,goal=0;vector<Cut> cuts;vector<Table> tables;vector<int> weights;long long nodes=0;vector<int> solution;
 bool dfs(vector<Mask> D){
   nodes++;
   bool changed=true;
   while(changed){changed=false;
     int lo=0,hi=0;for(auto d:D){if(!d)return false;lo+=low(d);hi+=high(d);}
     if(lo>goal||hi<goal)return false;
     for(int i=0;i<n;i++){
       Mask a=D[i]&range(max(low(D[i]),goal-hi+high(D[i])),min(high(D[i]),goal-lo+low(D[i])));
       if(!a)return false;if(a!=D[i]){changed=true;D[i]=a;}
     }
     for(auto& c:cuts){int b=c.cost;for(int j:c.I)b-=low(D[j]);if(b<0)return false;
       for(int j:c.I){Mask a=D[j]&range(low(D[j]),min(high(D[j]),low(D[j])+b));
          if(a!=D[j]){changed=true;D[j]=a;}}
     }
     for(auto& t:tables)if(!t.filter(D,changed))return false;
   }
   int best=-1,score=-1;
   for(int i=0;i<n;i++)if(popcount(D[i])>1){int s=1000*weights[i]/(popcount(D[i])-1);if(s>score){score=s;best=i;}}
   if(best<0){solution.clear();for(auto d:D)solution.push_back(low(d));return true;}
   Mask vals=D[best];
   for(Mask a=vals;a;a&=a-1){D[best]=a&-a;if(dfs(D))return true;}
   return false;
 }
 void process(istream& f){
  int nc,nt;f>>n>>goal>>nc>>nt;weights.assign(n,0);vector<Mask> D(n);
  for(int i=0;i<n;i++){int c;f>>c;D[i]=range(0,c);}
  for(int j=0;j<nc;j++){int k,b;f>>k>>b;Cut c;c.cost=b;c.I.resize(k);for(int& i:c.I){f>>i;weights[i]++;}cuts.push_back(c);}
  for(int j=0;j<nt;j++){int k,b;f>>k>>b;Table t;t.I.resize(k);for(int& i:t.I){f>>i;weights[i]+=3;}
     t.length=b;t.support.resize(k);for(auto& ls:t.support)for(auto& vs:ls)vs.assign((b+63)/64,0);
     for(int l=0;l<b;l++)for(int q=0;q<k;q++){int v;f>>v;if(v<0||v>=20)exit(3);t.support[q][v][l/64]|=uint64_t(1)<<(l%64);}
     tables.push_back(std::move(t));}
  bool yes=dfs(D);cout<<nodes<<" "<<yes;for(int v:solution)cout<<" "<<v;cout<<endl;
 }
};
int main(int argc,char**argv){for(int i=1;i<argc;i++){ifstream f(argv[i]);if(!f)return 2;cout<<argv[i]<<" ";Run r;r.process(f);}}
