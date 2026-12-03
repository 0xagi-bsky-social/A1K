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
constexpr int MAXN=512, W=8;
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
int target=24,n;long long nodes=0;bool witness=false;
vector<Vec> fixedCells;Vec F,A,taken;
Set adj[38][MAXN];
vector<Set> forbidden;
bool sf(int a,int b,int c){return (a&b)==(b&c)&&(b&c)==(a&c);}
void dfs(int depth,Set live){
 nodes++;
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
  taken.push_back(v);dfs(depth+1,next);taken.pop_back();if(witness)return;
 }
}
int main(int argc,char**argv){
 if(argc!=2)return 2;int board=stoi(argv[1]);string l;ifstream in("pair_portfolio_10_8.txt");
 for(int j=0;j<=282;j++)getline(in,l);istringstream ss(l);Vec a,b;bool second=false;for(int t;ss>>t;)if(t<0)second=true;else(second?b:a).push_back(t);
 int mask=0;for(int x:a)mask|=x;for(int x:b)mask|=x;int k=bit_width(unsigned(mask)),R=15<<k;F.push_back(R);for(int x:a)F.push_back(x|(1<<k));for(int x:b)F.push_back(x|(2<<k));
 for(int v=0;v<(1<<board);v++)if(popcount(unsigned(v))==4&&find(F.begin(),F.end(),v)==F.end()&&(v&R)!=(1<<k)&&(v&R)!=(2<<k)){
 bool ok=true;for(int i=0;ok&&i<int(F.size());i++)for(int j=0;j<i;j++)if(sf(F[i],F[j],v)){ok=false;break;}if(ok)A.push_back(v);}
 A.erase(remove_if(A.begin(),A.end(),[&](int x){return x&(3<<k);}),A.end());n=A.size();if(n>MAXN)return 3;
 auto joint=[&](int x,int y){return none_of(F.begin(),F.end(),[&](int f){return sf(f,x,y);});};
 // Stable static order favors sparse vertices in reverse color branching.
 Vec deg(n);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(joint(A[i],A[j])){++deg[i];++deg[j];}
 Vec order(n);iota(order.begin(),order.end(),0);stable_sort(order.begin(),order.end(),[&](int i,int j){return deg[i]>deg[j];});
 Vec old=A;for(int i=0;i<n;i++)A[i]=old[order[i]];
 Set live;for(int i=0;i<n;i++){live.set(i);for(int j=0;j<i;j++)if(joint(A[i],A[j])){adj[0][i].set(j);adj[0][j].set(i);}}
 forbidden.resize(n*n);
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(adj[0][i].has(j))for(int k=0;k<j;k++)if(adj[0][i].has(k)&&adj[0][j].has(k)&&sf(A[i],A[j],A[k])){
  forbidden[i*n+j].set(k);forbidden[j*n+i].set(k);forbidden[i*n+k].set(j);forbidden[k*n+i].set(j);forbidden[j*n+k].set(i);forbidden[k*n+j].set(i);
 }
 cout<<"board "<<board<<" fixed "<<F.size()<<" optional rows "<<n<<" target "<<target<<endl;
 auto time=chrono::steady_clock::now();dfs(0,live);
 cout<<"completed board "<<board<<" nodes "<<nodes<<" extensions "<<witness<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-time).count()<<endl;
 return witness?4:0;
}
