#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
constexpr int V=BOARD,full=(1<<V)-1,columns=V*(V-1)*(V-2)*(V-3)/24;
using Bits=bitset<columns>;
int pop(int x){return popcount(unsigned(x));}
bool sf(int a,int b,int c){return (a&b)==(a&c)&&(a&b)==(b&c);}
#include "pair_tail.hpp"
int main(int argc,char**argv){
 assert(argc==6);ifstream in(argv[1]),ids(argv[2]);int k=stoi(argv[3]),m=stoi(argv[4]);
 ofstream out(argv[5],ios::app);assert(in&&ids&&out);array<bool,14000> requested{};int i;while(ids>>i)requested.at(i)=true;
 int num=0,p=1<<(V-2),q=1<<(V-1);
 for(string line;getline(in,line);){istringstream data(line);int d,r;data>>d;if(d!=k)continue;int id=num++;if(!requested.at(id))continue;
   vector<int>H;while(data>>r){assert(r<p);H.push_back(p|r);H.push_back(q|r);}
   vector<int>options;for(unsigned r=15;r<=full;){unsigned lo=r&-r,up=r+lo,next=up+(((r^up)/lo)>>2);
     if(find(H.begin(),H.end(),r)==H.end()){
       bool ok=true;for(int i=0;i<int(H.size())&&ok;i++)for(int j=0;j<i;j++)if(sf(r,H[i],H[j])){ok=false;break;}
       if(ok)options.push_back(r);
     }r=next;
   }
   ExactTail tail;bool yes=tail.possible(H,options,55-int(H.size()),m);
   out<<id<<' '<<yes<<' '<<tail.nodes<<' '<<options.size()<<endl;
   if(yes){assert(tail.fixed.size()==55);out<<"witness";for(int x:tail.fixed)out<<' '<<x;out<<endl;return 42;}
 }
}
