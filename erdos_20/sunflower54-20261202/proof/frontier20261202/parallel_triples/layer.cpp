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

int pop(int x){return popcount(unsigned(x));}
bool sf(int a,int b,int c){return (a&b)==(a&c)&&(a&b)==(b&c);}
namespace n96 { constexpr int columns=96; using Bits=bitset<columns>;
#include "layer.hpp"
}
namespace n192 { constexpr int columns=192; using Bits=bitset<columns>;
#include "layer.hpp"
}
namespace n384 { constexpr int columns=384; using Bits=bitset<columns>;
#include "layer.hpp"
}
namespace n768 { constexpr int columns=768; using Bits=bitset<columns>;
#include "layer.hpp"
}
namespace n1536 { constexpr int columns=1536; using Bits=bitset<columns>;
#include "layer.hpp"
}
namespace n3060 { constexpr int columns=3060; using Bits=bitset<columns>;
#include "layer.hpp"
}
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
   bool yes=false;long long nodes=0;std::vector<int>witness;
   auto check=[&](auto&tail){yes=tail.possible(H,options,55-int(H.size()),m);nodes=tail.nodes;if(yes)witness=tail.fixed;};
   if(options.size()<=96){n96::ExactTail tail;check(tail);} else if(options.size()<=192){n192::ExactTail tail;check(tail);} else if(options.size()<=384){n384::ExactTail tail;check(tail);} else if(options.size()<=768){n768::ExactTail tail;check(tail);} else if(options.size()<=1536){n1536::ExactTail tail;check(tail);} else if(options.size()<=3060){n3060::ExactTail tail;check(tail);} else assert(false);
   out<<id<<' '<<yes<<' '<<nodes<<' '<<options.size()<<endl;
   if(yes){assert(witness.size()==55);out<<"witness";for(int x:witness)out<<' '<<x;out<<endl;return 42;}
 }
}
