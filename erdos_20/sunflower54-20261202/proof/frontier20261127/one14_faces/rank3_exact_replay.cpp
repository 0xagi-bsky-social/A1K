// Compare every subset of the literal union with every member of every large rank-three type.
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
#include <cstdint>
using namespace std;
int main(int argc,char**argv){
 if(argc!=2)return 2;ifstream f(argv[1]);if(!f)return 3;
 array<int,21> types{},found{};array<uint64_t,21> tests{};string line;
 while(getline(f,line)){
  istringstream s(line);int d,x;s>>d;if(d<13)continue;
  vector<unsigned> rows;unsigned U=0;while(s>>x){rows.push_back(x);U|=x;}assert(int(rows.size())==d&&d<=20);
  ++types[d];unsigned t=U;bool exact=false;
  for(;;){
   ++tests[d];bool ok=true;
   for(unsigned r:rows)if(!has_single_bit(r&t)){ok=false;break;}
   if(ok){exact=true;break;}if(!t)break;t=(t-1)&U;
  }
  found[d]+=exact;
 }
 for(int d=13;d<=20;++d){cout<<d<<' '<<types[d]<<' '<<tests[d]<<' '<<found[d]<<'\n';assert(found[d]==0);}
 assert(types[13]==454);
}
