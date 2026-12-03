// Simultaneous physical third-cell and neighborhood feasibility on sixteen exterior labels.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using V=vector<int>;using HSet=bitset<1820>;using TSet=bitset<560>;
constexpr int S=16;vector<HSet> Hbad;vector<TSet>Tbad;array<HSet,S> hsite;array<TSet,S>tsite;
HSet allH;TSet allT;array<HSet,560> hits,usable;array<TSet,560> compatible;V T,H;int tid[1<<S];
int idx(int i,int j){if(i<j)swap(i,j);return i*(i+1)/2+j;}
template<class B,class Col>B forbid(int x,int y,B b,const Col& cols){
 for(int t=x&y;t;t&=t-1)b&=cols[countr_zero(unsigned(t))];
 for(int t=x^y;t;t&=t-1)b&=~cols[countr_zero(unsigned(t))];return b;
}
void init(){
 for(int m=0;m<(1<<S);m++){int k=popcount(unsigned(m));if(k==3){tid[m]=T.size();T.push_back(m);}if(k==4)H.push_back(m);}
 for(int j=0;j<int(H.size());j++){allH[j]=1;for(int k=0;k<S;k++)if(H[j]>>k&1)hsite[k][j]=1;}
 for(int j=0;j<int(T.size());j++){allT[j]=1;for(int k=0;k<S;k++)if(T[j]>>k&1)tsite[k][j]=1;}
 int n=T.size();Hbad.resize(n*(n+1)/2);Tbad.resize(n*(n+1)/2);
 for(int i=0;i<n;i++){for(int k=0;k<S;k++)if(T[i]>>k&1)hits[i]|=hsite[k];
   for(int j=0;j<n;j++)if(i!=j&&(T[i]&T[j]))compatible[i][j]=1;
   for(int j=0;j<=i;j++){Hbad[idx(i,j)]=forbid(T[i],T[j],allH,hsite);Tbad[idx(i,j)]=forbid(T[i],T[j],allT,tsite);}
 }
}
bool sf(int a,int b,int c){return !((a&b&~c)|(a&c&~b)|(b&c&~a));}
V F,colors,selected;int cGoal;long long decisions,limit;bool incomplete;
bool necessary(const HSet& pool,const V& chosen){
 if(pool.count()<20)return false;
 for(int k=0;k<S;k++)if((pool&~hsite[k]).count()<9)return false;
 for(int i=0;i<int(F.size());i++){
  int missed=0;for(int j=0;j<int(F.size());j++)if(colors[i]!=colors[j])missed+=!(T[F[i]]&T[F[j]]);
  for(int j:chosen)missed+=!(T[F[i]]&T[j]);
  if((pool&hits[F[i]]).count()<unsigned(missed)||(pool&~hits[F[i]]).none())return false;
 }
 for(int j:chosen){
  unsigned missed=0;for(int f:F)missed+=!(T[f]&T[j]);if((pool&hits[j]).count()<missed||(pool&~hits[j]).none())return false;
 }
 return true;
}

vector<array<int,560>> autos;
long long tails=0,hnodes=0;bool globalBudget=false;
int Htriangle(int x,int y,int z){return !((x&y&~z)|(y&z&~x)|(x&z&~y));}
void symmetry(const V&A,const V&B){

 autos.clear();int as=0,bs=0;for(int i:A)as|=T[i];for(int i:B)bs|=T[i];
 auto add=[&](const array<int,S>& image){
   array<int,560> tr{};
   for(int j=0;j<560;j++){int y=0;for(int x=T[j];x;x&=x-1)y|=1<<image[countr_zero(unsigned(x))];tr[j]=tid[y];}autos.push_back(tr);
 };
 auto addPerm=[&](V source,V dest){array<int,S> image; iota(image.begin(),image.end(),0);for(int j=0;j<int(source.size());j++)image[source[j]]=dest[j];add(image);};
 auto autom=[&](const V&family,int mask,int common){
  vector<array<int,S>> all;V degree(S),order;for(int i:family)for(int q=T[i];q;q&=q-1)degree[countr_zero(unsigned(q))]++;
  for(int j=0;j<S;j++)if(mask>>j&1)order.push_back(j);
  array<int,S> perm;iota(perm.begin(),perm.end(),0);
  auto dfs=[&](auto&&self,int i,int used)->void{
   if(i==int(order.size())){for(int id:family){int y=0;for(int v=T[id];v;v&=v-1)y|=1<<perm[countr_zero(unsigned(v))];
     if(find(family.begin(),family.end(),tid[y])==family.end())return;}all.push_back(perm);return;}
   int x=order[i];for(int y:order)if(!(used>>y&1)&&degree[x]==degree[y]&&!(((common>>x)^(common>>y))&1)){perm[x]=y;self(self,i+1,used|(1<<y));}
  };dfs(dfs,0,0);return all;
 };
 auto aa=autom(A,as,as&bs),bb=autom(B,bs,as&bs);array<int,S> id; iota(id.begin(),id.end(),0);
 for(auto& pa:aa)for(auto& pb:bb){
   bool agree=true;for(int m=as&bs;m;m&=m-1){int j=countr_zero(unsigned(m));if(pa[j]!=pb[j]){agree=false;break;}}
   if(!agree||autos.size()>=1600)continue;auto both=pa;for(int m=bs;m;m&=m-1){int j=countr_zero(unsigned(m));both[j]=pb[j];}
   if(both!=id)add(both);
 }

 V outside;for(int j=0;j<16;j++)if(!((as|bs)>>j&1))outside.push_back(j);
 for(int j=1;j<int(outside.size());j++){V d=outside;swap(d[j],d[j-1]);addPerm(outside,d);}
}
bool canonicalSelected(){
 V image;for(auto&p:autos){image.clear();for(int i:selected)image.push_back(p[i]);sort(image.begin(),image.end());if(image<selected)return false;}return true;
}
bool terminal(const HSet& hp){
 ++tails;V pool,allfixed=F;allfixed.insert(allfixed.end(),selected.begin(),selected.end());for(size_t q=hp._Find_first();q<1820;q=hp._Find_next(q))pool.push_back(H[q]);
 int n=pool.size();using P=bitset<256>;if(n>256){globalBudget=true;return true;}
 vector<P> base(n);vector<P> block(n*n);array<P,S> cols{};P universe;for(int i=0;i<n;i++){
  universe[i]=1;for(int j=0;j<S;j++)if(pool[i]>>j&1)cols[j][i]=1;}
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  if(!(pool[i]&pool[j]))continue;bool allowed=true;for(int f:allfixed)if(Htriangle(pool[i],pool[j],T[f])){allowed=false;break;}if(!allowed)continue;
  base[i][j]=base[j][i]=1;block[i*n+j]=block[j*n+i]=forbid(pool[i],pool[j],universe,cols);
 }
 V req;vector<P> special;
 for(int i=0;i<int(allfixed.size());i++){int x=T[allfixed[i]],miss=0,ci=i<int(F.size())?colors[i]:2;for(int j=0;j<int(allfixed.size());j++){
    int cj=j<int(F.size())?colors[j]:2;if(ci!=cj&&!(x&T[allfixed[j]]))++miss;
  }
  P hit;for(int j=0;j<n;j++)hit[j]=bool(pool[j]&x);
  special.push_back(hit);req.push_back(miss);special.push_back(universe&~hit);req.push_back(1);
 }
 for(int j=0;j<S;j++){special.push_back(universe&~cols[j]);req.push_back(9);}
 vector<vector<P>> g(21,vector<P>(n));g[0]=base;
 auto dfs=[&](auto&&self,P live,int k,int d)->bool{
    ++hnodes;if(hnodes>10000000){globalBudget=true;return true;}
    for(int i=0;i<int(req.size());i++)if(req[i]>0&&(req[i]>k||(live&special[i]).count()<unsigned(req[i])))return false;
    if(!k)return true;if(live.count()<unsigned(k))return false;
    vector<P> coloring;for(P left=live;left.any();){P cell,can=left;
      while(can.any()){int j=can._Find_first();cell[j]=1;can[j]=0;can&=~g[d][j];}coloring.push_back(cell);left&=~cell;}
    for(int color=int(coloring.size())-1;color>=k-1;color--)for(P cur=coloring[color];cur.any();){
      int j=cur._Find_first();cur[j]=0;live[j]=0;P next=live&g[d][j];if(next.count()+1<unsigned(k))continue;
      for(size_t u=next._Find_first();u<256;u=next._Find_next(u))g[d+1][u]=g[d][u]&~block[j*n+u];
      for(int i=0;i<int(req.size());i++)req[i]-=special[i][j];bool b=self(self,next,k-1,d+1);for(int i=0;i<int(req.size());i++)req[i]+=special[i][j];
      if(b)return true;
    }return false;
 };return dfs(dfs,universe,20,0);
}
bool probe(TSet candidates,HSet pool,int remaining){
 if(++decisions>limit){incomplete=true;return true;}
 if(!remaining)return necessary(pool,selected)&&terminal(pool);
 if(int(candidates.count())<remaining)return false;
 while(int(candidates.count())>=remaining){
  int j=candidates._Find_first();candidates[j]=0;HSet nextH=pool&usable[j];
  if(nextH.count()<20)continue;
  TSet next=candidates&compatible[j];if(int(next.count())+1<remaining)continue;
  for(int k:selected)next&=~Tbad[idx(k,j)];
  if(int(next.count())+1<remaining)continue;
  selected.push_back(j);bool ans=canonicalSelected()&&necessary(nextH,selected)&&probe(next,nextH,remaining-1);selected.pop_back();if(ans)return true;
 }
 return false;
}
void run(int id,const string& l){
 F.clear();colors.clear();selected.clear();decisions=0;incomplete=false;V A,B;istringstream in(l);int z;bool sec=false;
 while(in>>z){if(z<0){sec=true;continue;}if(z>=(1<<S)){cout<<id<<" result support"<<endl;return;}int j=tid[z];(sec?B:A).push_back(j);F.push_back(j);colors.push_back(sec);}
 symmetry(A,B);hnodes=tails=0;globalBudget=false;HSet hp=allH;TSet cp=allT;for(int x:A)for(int y:B){hp&=~Hbad[idx(x,y)];cp&=~Tbad[idx(x,y)];}
 int nh=hp.count(),nc=cp.count();
 if(nh<20||nc<cGoal||!necessary(hp,{})){cout<<id<<" H "<<nh<<" C "<<nc<<" nodes 0 result closed"<<endl;return;}
 for(size_t j=cp._Find_first();j<560;j=cp._Find_next(j)){
  HSet pool=hp;for(int f:F)pool&=~Hbad[idx(f,j)];
  if(pool.count()<20||!necessary(pool,{int(j)}))cp[j]=0;
  else usable[j]=pool;
 }
 bool yes=probe(cp,hp,cGoal);cout<<id<<" H "<<nh<<" C "<<nc<<" filtered "<<cp.count()<<" nodes "<<decisions<<" tails "<<tails<<" Hnodes "<<hnodes<<" result "<<(incomplete||globalBudget?"budget":yes?"relaxed":"closed")<<endl;
}
int main(int argc,char**argv){if(argc!=5)return 2;init();int a=stoi(argv[1]),b=stoi(argv[2]);cGoal=stoi(argv[3]);limit=stoll(argv[4]);string l;vector<string> all;ifstream in("pair_portfolio_"+to_string(a)+"_"+to_string(b)+".txt");while(getline(in,l))all.push_back(l);int id;while(cin>>id)run(id,all.at(id));}
