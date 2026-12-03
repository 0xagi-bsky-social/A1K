// Integer domain consistency solver for exterior trace systems.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;using Mask=uint32_t;
int low(Mask m){return countr_zero(m);}int high(Mask m){return 31-countl_zero(m);}
Mask range(int lo,int hi){return lo>hi?0u:((1u<<(hi+1))-1)^((1u<<lo)-1);}
struct Cut{vector<int> I;int cost;};
struct Table{vector<int> I;vector<vector<int>> values;};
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
     for(auto& t:tables){vector<Mask> valid(t.I.size());bool any=false;
        for(auto& row:t.values){bool good=true;for(int j=0;j<int(t.I.size());j++)if(!(D[t.I[j]]&(1u<<row[j]))){good=false;break;}
          if(good){any=true;for(int j=0;j<int(t.I.size());j++)valid[j]|=1u<<row[j];}}
        if(!any)return false;
        for(int j=0;j<int(t.I.size());j++)if(D[t.I[j]]!=valid[j]){changed=true;D[t.I[j]]=valid[j];}
     }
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
     t.values.resize(b,vector<int>(k));for(auto& r:t.values)for(int& v:r)f>>v;tables.push_back(t);}
  bool yes=dfs(D);cout<<nodes<<" "<<yes;for(int v:solution)cout<<" "<<v;cout<<endl;
 }
};
int main(int argc,char**argv){for(int i=1;i<argc;i++){ifstream f(argv[i]);if(!f)return 2;cout<<argv[i]<<" ";Run r;r.process(f);}}
