// Meet in the middle: each admissible half-cover records its exact row incidence mask.
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <sstream>
#include <unordered_set>
#include <vector>
#include <zlib.h>
using namespace std;
int main(int argc,char**argv){
 if(argc!=4)return 2;array<long long,28> count{},found{};
 for(int q=1;q<argc;++q){
  gzFile z=gzopen(argv[q],"rb");assert(z);char buf[4000];
  while(gzgets(z,buf,sizeof(buf))){
   istringstream f(buf);string a,b,h;int n,v;f>>a>>b>>n>>v;assert(b=="BIG"&&v<24);
   vector<unsigned> at(v);int ix=0;while(f>>h){
    unsigned row=stoul(h,0,16);assert(popcount(row)==4);
    for(;row;row&=row-1)at[countr_zero(row)]|=1u<<ix;
    ++ix;
   }assert(ix==n);
   vector<unsigned> half[2];
   for(int side=0;side<2;++side){
    vector<unsigned>& reachable=half[side];reachable.push_back(0);
    for(int i=side;i<v;i+=2){
     auto prev=reachable.size();
     for(size_t j=0;j<prev;++j)if(!(reachable[j]&at[i]))reachable.push_back(reachable[j]|at[i]);
    }
   }
   unordered_set<unsigned> left(half[0].begin(),half[0].end());bool yes=false;
   for(auto x:half[1])if(left.count(((1u<<n)-1)^x)){yes=true;break;}
   ++count[n];found[n]+=yes;
  }assert(gzeof(z));gzclose(z);
 }
 for(int d=21;d<=27;++d){cout<<d<<' '<<count[d]<<' '<<found[d]<<'\n';assert(!found[d]);}
}
