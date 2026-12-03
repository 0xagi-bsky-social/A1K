// Exact dynamic compatibility search for extensions of the last marked pair.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <vector>
using namespace std;
constexpr int MAXN=1024, W=16;
struct Set{
 array<unsigned long long,W> v{};
 void set(int i){v[i/64]|=1ull<<(i%64);}
 void clear(int i){v[i/64]&=~(1ull<<(i%64));}
 bool has(int i)const{return v[i/64]>>(i%64)&1;}
 int first()const{for(int k=0;k<W;k++)if(v[k])return 64*k+countr_zero(v[k]);return -1;}
 int count()const{int n=0;for(auto x:v)n+=popcount(x);return n;}
 Set intersect(const Set&s)const{Set t;for(int k=0;k<W;k++)t.v[k]=v[k]&s.v[k];return t;}
 void remove(const Set&s){for(int k=0;k<W;k++)v[k]&=~s.v[k];}
};
using Vec=vector<int>;
int target=24,n;long long nodes=0,limit=30000;bool witness=false,stalled=false;
vector<Vec> fixedCells;Vec F,A,taken;
Set adj[38][MAXN];
vector<Set> forbidden;
bool sf(int a,int b,int c){return (a&b)==(b&c)&&(b&c)==(a&c);}
void dfs(int depth,Set live){
 if(++nodes>limit){stalled=true;return;}
 if(depth==target){cout<<"solution";for(int x:taken)cout<<' '<<A[x];cout<<endl;witness=true;return;}
 int need=target-depth;if(live.count()<need)return;
 Set pool=live;array<int,MAXN> seq,cap;int fill=0,color=0;
 while(pool.first()>=0){
  color++;Set same=pool;
  for(int u=same.first();u>=0;u=same.first()){
   pool.clear(u);same.clear(u);same.remove(adj[depth][u]);seq[fill]=u;cap[fill++]=color;
  }
 }
 if(color<need)return;
 while(fill){
  --fill;if(cap[fill]<need)return;int v=seq[fill];live.clear(v);
  Set next=live.intersect(adj[depth][v]);if(next.count()<need-1)continue;
  for(Set rest=next;int(rest.first())>=0;){
   int u=rest.first();rest.clear(u);
   adj[depth+1][u]=adj[depth][u];adj[depth+1][u].remove(forbidden[v*n+u]);
  }
  taken.push_back(v);dfs(depth+1,next);taken.pop_back();if(witness||stalled)return;
 }
}
void search(int board,int tA,int tB,int ID,const string& l){
 nodes=0;witness=stalled=false;F.clear();A.clear();taken.clear();for(auto& x:adj[0])x=Set{};
 istringstream ss(l);Vec a,b;bool second=false;for(int t;ss>>t;)if(t<0)second=true;else(second?b:a).push_back(t);
 int mask=0;for(int x:a)mask|=x;for(int x:b)mask|=x;int k=bit_width(unsigned(mask)),R=15<<k;F.push_back(R);for(int x:a)F.push_back(x|(1<<k));for(int x:b)F.push_back(x|(2<<k));
 for(int j=0;j<board;j++)for(int h=0;h<j;h++)for(int o=0;o<h;o++)for(int u=0;u<o;u++){int v=(1<<j)|(1<<h)|(1<<o)|(1<<u);if(find(F.begin(),F.end(),v)!=F.end())continue;
 // In the two programs below we explicitly request the actual two cell sizes.
 // Larger marked sizes are excluded separately before applying this implication.
 if((v&R)==(1<<k)||(v&R)==(2<<k))continue;
 bool ok=true;for(int i=0;ok&&i<int(F.size());i++)for(int j=0;j<i;j++)if(sf(F[i],F[j],v)){ok=false;break;}if(ok)A.push_back(v);}
 n=A.size();if(n>MAXN){cout<<ID<<" pool "<<n<<" oversized"<<endl;return;}
 auto joint=[&](int x,int y){return none_of(F.begin(),F.end(),[&](int f){return sf(f,x,y);});};
 // Stable static order favors sparse vertices in reverse color branching.
 Vec deg(n);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(joint(A[i],A[j])){++deg[i];++deg[j];}
 Vec order(n);iota(order.begin(),order.end(),0);stable_sort(order.begin(),order.end(),[&](int i,int j){return deg[i]>deg[j];});
 Vec old=A;for(int i=0;i<n;i++)A[i]=old[order[i]];
 Set live;for(int i=0;i<n;i++){live.set(i);for(int j=0;j<i;j++)if(joint(A[i],A[j])){adj[0][i].set(j);adj[0][j].set(i);}}
 forbidden.assign(n*n,Set{});
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(adj[0][i].has(j))for(int k=0;k<j;k++)if(adj[0][i].has(k)&&adj[0][j].has(k)&&sf(A[i],A[j],A[k])){
  forbidden[i*n+j].set(k);forbidden[j*n+i].set(k);forbidden[i*n+k].set(j);forbidden[k*n+i].set(j);forbidden[j*n+k].set(i);forbidden[k*n+j].set(i);
 }
 target=55-F.size();dfs(0,live);
 cout<<ID<<" pool "<<n<<" nodes "<<nodes<<" result "<<(stalled?"budget":witness?"witness":"closed")<<endl;
}
int main(int argc,char**argv){
 if(argc!=6)return 2;int a=stoi(argv[1]),b=stoi(argv[2]),v=stoi(argv[3]);limit=stoll(argv[4]);target=stoi(argv[5]);string line;vector<string> records;ifstream in("pair_portfolio_"+to_string(a)+"_"+to_string(b)+".txt");
 while(getline(in,line))records.push_back(line);for(int id;cin>>id;){if(id<0||id>=int(records.size()))return 3;search(v,a,b,id,records[id]);}return 0;
}
