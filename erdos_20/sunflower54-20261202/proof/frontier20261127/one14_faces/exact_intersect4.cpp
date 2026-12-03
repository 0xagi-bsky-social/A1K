// Test all exact transversals of the imported large intersecting four-set census.
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <zlib.h>
using namespace std;
int main(int argc,char**argv){
 if(argc!=5)return 2;ofstream sol(argv[1]);array<long long,28> total{},good{};
 for(int k=2;k<argc;++k){
  gzFile f=gzopen(argv[k],"rb");assert(f);char buf[4000];
  while(gzgets(f,buf,sizeof(buf))){
   istringstream in(buf);string id,tag,s;int n,span;in>>id>>tag>>n>>span;assert(tag=="BIG"&&n>=21&&n<=27&&span<24);
   vector<unsigned> edges;array<unsigned,24> incidence{};while(in>>s)edges.push_back(stoul(s,0,16));assert(int(edges.size())==n);
   for(int i=0;i<n;++i)for(unsigned z=edges[i];z;z&=z-1)incidence[countr_zero(z)]|=1u<<i;
   auto rec=[&](auto&& self,unsigned left,unsigned chosen)->bool{
    if(!left){sol<<n<<' '<<total[n]<<' '<<id<<' '<<chosen<<'\n';return true;}
    unsigned best=0;int least=5;
    for(unsigned r=left;r;r&=r-1){
     unsigned options=0;for(unsigned p=edges[countr_zero(r)];p;p&=p-1){
      int a=countr_zero(p);if((incidence[a]&left)==incidence[a])options|=1u<<a;
     }
     if(!options)return false;
     if(popcount(options)<least){least=popcount(options);best=options;}
    }
    for(unsigned b=best;b;b&=b-1){int a=countr_zero(b);if(self(self,left^incidence[a],chosen|(1u<<a)))return true;}
    return false;
   };
   good[n]+=rec(rec,(1u<<n)-1,0);++total[n];
  }
  assert(gzeof(f));gzclose(f);
 }
 for(int n=21;n<=27;++n)cout<<n<<' '<<total[n]<<' '<<good[n]<<'\n';
}
