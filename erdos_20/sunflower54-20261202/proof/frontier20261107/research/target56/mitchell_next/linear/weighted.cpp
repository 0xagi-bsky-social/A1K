// Enumerate completions of the rows at a fixed site on the nineteen-site board.
// Every accepted choice remains compatible with the entire original eight-core.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using M=unsigned;
using std::vector;
using B=__uint128_t;
int first(B x){return (uint64_t)x?std::countr_zero((uint64_t)x):64+std::countr_zero((uint64_t)(x>>64));}
int card(B x){return std::popcount((uint64_t)x)+std::popcount((uint64_t)(x>>64));}
bool flower(M a,M b,M c){return (a&b)==(a&c)&&(a&b)==(b&c);}
struct Search{
 vector<M> core,rows;
 vector<int> w; vector<M> best_rows;
 std::vector<int> weights; vector<M> requested;
 std::array<B,128> adj{},baseadj{};
 std::array<std::array<B,128>,128> bans{};
 int used=0,best=0,baseval=0,maxweight=0,limit;
 uint64_t nodes=0;
 bool check9(vector<M> const& f){
    if(f.size()<9)return false;
    // Does the disjointness graph of the residual triples have an
    // independent set of size nine? Branch on the endpoints of one edge.
    int d=f.size();unsigned all=(1u<<d)-1;std::array<unsigned,16> neighbors{};
    for(int i=0;i<d;++i)for(int j=0;j<i;++j)if(!(f[i]&f[j]))neighbors[i]|=1u<<j,neighbors[j]|=1u<<i;
    auto large=[&](auto&& self,unsigned s)->bool{
      if(std::popcount(s)<9)return false;
      for(unsigned z=s;z;z&=z-1){int i=std::countr_zero(z);if(unsigned e=neighbors[i]&s)
        return self(self,s^(1u<<i))||self(self,s^(e&-e));}
      return true;
    };return large(large,all);
 }
 void dfs(B pool,int score,vector<M>& f,std::array<B,128> const& a){
    ++nodes; if(score>best){best=score;best_rows=f;}
    if(score+(16-(int)f.size())*maxweight<=best||!pool)return;
    vector<int> vs,ub;int total=0;
    while(pool){
      B cand=pool;int big=0;
      while(cand){
        int x=first(cand);B b=B(1)<<x;pool^=b;cand&=~(a[x]|b);
        big=std::max(big,w[x]);vs.push_back(x);ub.push_back(total+big);
      }total+=big;
    }
    B remain=0;for(int x:vs)remain|=B(1)<<x;
    for(int i=(int)vs.size()-1;i>=0;--i){
      if(score+ub[i]<=best)return;
      int x=vs[i];remain^=B(1)<<x;f.push_back(rows[x]);
      if(!check9(f)){
        B work=remain&a[x];std::array<B,128> next{};
        for(B z=work;z;z&=z-1){int j=first(z);next[j]=a[j]&~bans[x][j];}
        dfs(work,score+w[x],f,next);
      }
      f.pop_back();
    }
 }
 void run(int n,int p,int mode){
    M bit=1u<<p;vector<M> f;
    auto wt=[&](M x){
      int val=0;
      if(mode==2)return weights[x];
      if(mode==0)return 1;
      for(M r:core)if(r&bit)val+=3+3*((x&r)==bit)-(std::popcount(x&r)==3);
      return val;
    };
    for(auto r:core)if(r&bit){f.push_back(r^bit);baseval+=wt(r);}
    vector<M> pool;
    if(mode==2){
      for(auto x: requested)pool.push_back(x);
    }else for(M x=bit;x<(1u<<n);++x)if((x&bit)&&std::popcount(x)==4&&std::find(core.begin(),core.end(),x)==core.end()){
      bool ok=true;for(unsigned i=0;ok&&i<core.size();++i)for(unsigned j=0;j<i;++j)if(flower(x,core[i],core[j])){ok=false;break;}
      if(ok&&wt(x)>0)pool.push_back(x);
    }
    std::sort(pool.begin(),pool.end(),[&](M a,M b){return std::pair{wt(a),a}>std::pair{wt(b),b};});
    for(auto x:pool){rows.push_back(x^bit);w.push_back(wt(x));maxweight=std::max(maxweight,wt(x));}
    if(rows.size()>=128)throw 1;
    for(int i=0;i<(int)pool.size();++i)for(int j=0;j<i;++j){
      bool ok=true;for(M r:core)if(flower(pool[i],pool[j],r)){ok=false;break;}
      if(ok){adj[i]|=B(1)<<j;adj[j]|=B(1)<<i;}
      for(int k=0;k<j;++k)if(flower(rows[i],rows[j],rows[k])){
        bans[i][j]|=B(1)<<k;bans[j][i]|=B(1)<<k;bans[i][k]|=B(1)<<j;
        bans[k][i]|=B(1)<<j;bans[k][j]|=B(1)<<i;bans[j][k]|=B(1)<<i;
      }
    }
    dfs((B(1)<<rows.size())-1,baseval,f,adj);
 }
};
int main(){
 int id,n,p,mode;while(std::cin>>id>>n>>p>>mode){
   Search S;for(int i=0;i<8;++i){M x;std::cin>>x;S.core.push_back(x);}
   if(mode==2){
     S.weights.assign(1u<<n,0);int k;std::cin>>k;
     for(int i=0;i<k;++i){unsigned x;int y;std::cin>>x>>y;S.weights.at(x)=y;if(y>0)S.requested.push_back(x);}
     S.run(n,p,mode);std::cout<<S.best<<" "<<S.best_rows.size();
     for(auto x:S.best_rows)std::cout<<" "<<(x|(1u<<p));std::cout<<std::endl;continue;
   }
   S.run(n,p,mode);std::cout<<id<<" "<<n<<" "<<p<<" "<<mode<<" "<<S.rows.size()<<" "<<S.best<<" "<<S.nodes<<std::endl;
 }
}
