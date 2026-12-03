// Simultaneous physical third-cell and neighborhood feasibility on sixteen exterior labels.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <fstream>
#include <iostream>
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
bool probe(TSet candidates,HSet pool,int remaining){
 if(++decisions>limit){incomplete=true;return true;}
 if(!remaining)return necessary(pool,selected);
 if(int(candidates.count())<remaining)return false;
 while(int(candidates.count())>=remaining){
  int j=candidates._Find_first();candidates[j]=0;HSet nextH=pool&usable[j];
  if(nextH.count()<20)continue;
  TSet next=candidates&compatible[j];if(int(next.count())+1<remaining)continue;
  for(int k:selected)next&=~Tbad[idx(k,j)];
  if(int(next.count())+1<remaining)continue;
  selected.push_back(j);bool ans=necessary(nextH,selected)&&probe(next,nextH,remaining-1);selected.pop_back();if(ans)return true;
 }
 return false;
}
void run(int id,const string& l){
 F.clear();colors.clear();selected.clear();decisions=0;incomplete=false;V A,B;istringstream in(l);int z;bool sec=false;
 while(in>>z){if(z<0){sec=true;continue;}if(z>=(1<<S)){cout<<id<<" result support"<<endl;return;}int j=tid[z];(sec?B:A).push_back(j);F.push_back(j);colors.push_back(sec);}
 HSet hp=allH;TSet cp=allT;for(int x:A)for(int y:B){hp&=~Hbad[idx(x,y)];cp&=~Tbad[idx(x,y)];}
 int nh=hp.count(),nc=cp.count();
 if(nh<20||nc<cGoal||!necessary(hp,{})){cout<<id<<" H "<<nh<<" C "<<nc<<" nodes 0 result closed"<<endl;return;}
 for(size_t j=cp._Find_first();j<560;j=cp._Find_next(j)){
  HSet pool=hp;for(int f:F)pool&=~Hbad[idx(f,j)];
  if(pool.count()<20||!necessary(pool,{int(j)}))cp[j]=0;
  else usable[j]=pool;
 }
 bool yes=probe(cp,hp,cGoal);cout<<id<<" H "<<nh<<" C "<<nc<<" filtered "<<cp.count()<<" nodes "<<decisions<<" result "<<(incomplete?"budget":yes?"relaxed":"closed")<<endl;
}
int main(int argc,char**argv){if(argc!=5)return 2;init();int a=stoi(argv[1]),b=stoi(argv[2]);cGoal=stoi(argv[3]);limit=stoll(argv[4]);string l;vector<string> all;ifstream in("pair_portfolio_"+to_string(a)+"_"+to_string(b)+".txt");while(getline(in,l))all.push_back(l);int id;while(cin>>id)run(id,all.at(id));}
