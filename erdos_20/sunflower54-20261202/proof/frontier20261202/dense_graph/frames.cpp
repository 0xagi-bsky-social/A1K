// For a complete p-star and the sole row of disjointness degree 18,
// try to place the few remaining members of its intersecting neighborhood.
#include <algorithm>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;
using M=unsigned;
bool sf(M a,M b,M c){return (a&b)==(a&c)&&(b&c)==(a&c);}
int main(int argc,char**argv){
 assert(argc==5);ifstream f(argv[1]);int v=stoi(argv[2]),d=stoi(argv[3]);ofstream out(argv[4]);assert(f&&out);
 vector<M>board;for(M x=0;x<(1u<<(v-1));x++)if(popcount(x)==4)board.push_back(x);
 int i=0,traces=0,rows=0,open=0;long long nodes=0;
 for(string ln;getline(f,ln);){
  istringstream s(ln);int k;s>>k;if(k!=d)continue;M used=0,t;vector<M>K;while(s>>t){used|=t;K.push_back(t);}
  if(used>=(1u<<(v-1))){++i;continue;}
  map<M,int>count;for(auto R:board){M trace=R&used;count[trace]++;}
  for(auto [trace,mult]:count){
   vector<M>A;for(auto e:K)if(!(e&trace))A.push_back(e);
   if(int(A.size())<d-1)continue;
   M r=*find_if(board.begin(),board.end(),[&](M x){return (x&used)==trace;});
   traces++;rows+=mult;
   vector<M>ext;for(auto y:board)if(!(r&y)&&all_of(A.begin(),A.end(),[&](M e){return (y&e)!=0;}))ext.push_back(y);
   int need=18-int(A.size());vector<M>F;int completions=0;
   auto visit=[&](auto&&self,const vector<M>&opts)->void{
    ++nodes;if(int(F.size())==need){completions++;out<<i<<' '<<r;for(auto P:K)out<<' '<<(P|(1u<<(v-1)));for(auto y:F)out<<' '<<y;out<<'\n';return;}
    for(int j=0;j<int(opts.size());j++){
     if(int(F.size())+int(opts.size())-j<need)return;
     M y=opts[j];vector<M>next;for(int u=j+1;u<int(opts.size());u++){
       M z=opts[u];if(!(z&y))continue;bool ok=none_of(K.begin(),K.end(),[&](M e){return sf(e,y,z);})&&none_of(F.begin(),F.end(),[&](M e){return sf(e,y,z);});
       if(ok)next.push_back(z);
     }F.push_back(y);self(self,next);F.pop_back();
    }
   };visit(visit,ext);
   if(completions)open++;
  }i++;
 }
 cout<<"board "<<v<<" grade "<<d<<" roots "<<i<<" high-intersection traces "<<traces<<" placements "<<rows<<" nodes "<<nodes<<" open traces "<<open<<endl;
}
