#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;using LL=long long;using Four=array<int,4>;struct Link{int d,W;vector<int> tokens;};
int main(int argc,char**argv){
 if(argc!=5)return 2;ifstream input(argv[1]),raw(argv[2]),uncol(argv[3]),colored(argv[4]);assert(input&&raw&&uncol&&colored);
 array<int,8> hist;int marked,gain,scale,size;for(int&v:hist)input>>v;input>>marked>>gain>>scale>>size;
 map<int,LL>z;for(int i=0;i<size;i++){int t;LL w;input>>t>>w;z.emplace(t,w);}
 ifstream ts("../../frontier20261120_push/next/tokens.txt");vector<int>deg;for(int d,a,b,c;ts>>d>>a>>b>>c;)deg.push_back(d);
 vector<Link> stars;for(auto* stream:{&uncol,&colored})for(string l;getline(*stream,l);){istringstream f(l);int d,w;f>>d>>w;if((stream==&colored)!=(d==marked)||!hist.at(d-8))continue;vector<int>v;for(int x;f>>x;)v.push_back(x);assert((int)v.size()==d);stars.push_back({d,w,v});}
 set<Four> all;Four a,b;while(raw>>a[0]>>a[1]>>a[2]>>a[3]>>b[0]>>b[1]>>b[2]>>b[3]){
  array<int,8>cnt{};bool ok=true;for(int j=0;j<4;j++){int d=deg[a[j]];if(++cnt.at(d-8)>hist[d-8])ok=false;if(d==marked)a[j]=b[j];}
  if(ok){sort(a.begin(),a.end());all.insert(a);}
 }vector<Four> rows(all.begin(),all.end());
 for(;;){set<int>present;for(auto r:rows)for(int t:r)present.insert(t);
  erase_if(stars,[&](auto const&s){return any_of(s.tokens.begin(),s.tokens.end(),[&](int t){return !present.count(t);});});
  present.clear();for(auto&s:stars)present.insert(s.tokens.begin(),s.tokens.end());
  if(!erase_if(rows,[&](auto&r){return any_of(r.begin(),r.end(),[&](int t){return !present.count(t);});}))break;
 }
 array<LL,8> caps;caps.fill(-1000000000000LL);
 for(auto&s:stars){LL v=1LL*scale*gain*s.W;for(int t:s.tokens)v-=z[t];caps[s.d-8]=max(caps[s.d-8],v);}
 LL rb=-1000000000000LL;for(auto r:rows){LL v=0;for(int t:r)v+=z[t];rb=max(rb,v);}
 LL total=56*rb;for(int j=0;j<8;j++)total+=hist[j]*caps[j];
 LL ceiling=hist[7]==4?12516:hist[7]==5?12552:12636;
 LL target=1LL*scale*(gain<0?-ceiling:gain*12492);
 cout<<"source stars "<<stars.size()<<" rows "<<rows.size()<<" gain "<<gain<<" scale "<<scale<<" upper "<<total<<" required "<<target<<" strict "<<(total<target)<<endl;
}
