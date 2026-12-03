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
#include "frame.hpp"
}
namespace n192 { constexpr int columns=192; using Bits=bitset<columns>;
#include "frame.hpp"
}
namespace n384 { constexpr int columns=384; using Bits=bitset<columns>;
#include "frame.hpp"
}
namespace n768 { constexpr int columns=768; using Bits=bitset<columns>;
#include "frame.hpp"
}
namespace n1536 { constexpr int columns=1536; using Bits=bitset<columns>;
#include "frame.hpp"
}
namespace n3060 { constexpr int columns=3060; using Bits=bitset<columns>;
#include "frame.hpp"
}
int main(int argc,char**argv){assert(argc==3);ifstream in(argv[1]);ofstream out(argv[2]);assert(in&&out);
int i=0,hi=1<<(V-1);for(string l;getline(in,l);){istringstream line(l);int id,r;line>>id;vector<int> F,options;while(line>>r)F.push_back(r);
for(unsigned x=15;x<unsigned(hi);){unsigned b=x&-x,up=x+b,next=up+(((x^up)/b)>>2);
 if((x&F[0])&&find(F.begin(),F.end(),x)==F.end()){
  bool good=true;for(int t=0;t<int(F.size())&&good;t++)for(int u=0;u<t;u++)if(sf(x,F[u],F[t])){good=false;break;}
  if(good)options.push_back(x);
 }x=next;}
 bool yes=false;long long nodes=0;
 auto check=[&](auto&tail){yes=tail.possible(F,options,55-int(F.size()),13);nodes=tail.nodes;if(yes){out<<"witness ";for(int x:tail.fixed)out<<x<<' ';out<<endl;}};
 if(options.size()<=96){n96::ExactTail t;check(t);} else if(options.size()<=192){n192::ExactTail t;check(t);} else if(options.size()<=384){n384::ExactTail t;check(t);} else if(options.size()<=768){n768::ExactTail t;check(t);} else if(options.size()<=1536){n1536::ExactTail t;check(t);} else if(options.size()<=3060){n3060::ExactTail t;check(t);} else assert(false);
 out<<i++<<' '<<id<<' '<<options.size()<<' '<<nodes<<' '<<yes<<'\n';if(yes)return 42;
}cout<<"closed frames "<<i<<endl;}
