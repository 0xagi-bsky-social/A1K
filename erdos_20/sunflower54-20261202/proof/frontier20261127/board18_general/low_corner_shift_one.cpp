#include <cassert>
// Three prescribed doubleton cells of size three, on fifteen ordinary sites.
#define main prior_main
#ifdef H19
#include "../board17_general/actual19_quick_H19.cpp"
constexpr int h=19;
#else
#include "../board17_general/actual19_quick_H20.cpp"
constexpr int h=20;
#endif
#undef main
using EdgeSet=bitset<105>;
struct Triangle{vector<int> edges;};
vector<int> edges;vector<Triangle> axes;array<array<HSet,455>,105> forbidH;array<array<TSet,455>,105> forbidT;
array<array<TSet,105>,105> edgePair;array<array<int,455>,455> equalRole;
int abEdges=3,leftEdges=3,rightEdges=1;bool tripleRequired=true;int counts[6];long long totalNodes,capNodes;
void trianglesInit(){
 init();int number[1<<S]{};for(int x=0;x<(1<<S);x++)if(popcount(unsigned(x))==2){number[x]=edges.size();edges.push_back(x);}
 for(int t:T){Triangle s{};for(int v=t;v;v&=v-1)s.edges.push_back(number[t^(v&-v)]);axes.push_back(s);
   for(int i=0;i<3;i++)axes.push_back(Triangle{{s.edges[(i+1)%3],s.edges[(i+2)%3]}});}
 axes.push_back(Triangle{{}});for(int i=0;i<105;i++)axes.push_back(Triangle{{i}});
 for(int i=0;i<105;i++){
   for(int j=0;j<455;j++){forbidH[i][j]=forbid(edges[i],T[j],allH,hsite);forbidT[i][j]=forbid(edges[i],T[j],allT,tsite);}
   for(int j=0;j<105;j++)edgePair[i][j]=forbid(edges[i],edges[j],allT,tsite);
 }
}
vector<int> possible(const V& family){vector<int> list;bool good[105];fill(good,good+105,true);
 for(int e=0;e<105;e++)for(int i=0;i<int(family.size())&&good[e];i++)for(int j=0;j<i;j++)if(sf(edges[e],T[family[i]],T[family[j]])){good[e]=false;break;}
 for(int t=0;t<int(axes.size());t++){bool ok=true;for(int e:axes[t].edges)ok&=good[e];if(ok)list.push_back(t);}return list;
}
bool seenAtCorner(int i,int j,const TSet& family){
 for(int a:axes[i].edges)for(int b:axes[j].edges)if((edgePair[a][b]&family).any())return false;return true;
}
V fixedTail;
#ifdef X_EIGHT
#include "eight_x_completion.hpp"
#endif
bool HExtension(const HSet& candidates){
 V live;for(size_t j=candidates._Find_first();j<1365;j=candidates._Find_next(j))live.push_back(H[j]);
#ifdef X_EIGHT
 assert(h==20&&fixedTail.size()==27);
 XCompletion rooted(fixedTail);
 if(rooted.domain.count()<7)return false;
#endif
 int n=live.size();if(n>256)return true;
 using P=bitset<256>;vector<P> g0(n),block(n*n);P all;array<P,S> col{};
 for(int i=0;i<n;i++){all[i]=1;for(int v=live[i];v;v&=v-1)col[countr_zero(unsigned(v))][i]=1;}
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
   if(!(live[i]&live[j]))continue;bool yes=true;for(int f:fixedTail)if(sf(live[i],live[j],f&((1<<S)-1))){yes=false;break;}
   if(yes){g0[i][j]=g0[j][i]=true;block[i*n+j]=block[j*n+i]=forbid(live[i],live[j],all,col);}
 }
 V quota;vector<P> categories;
 for(int f:fixedTail){int miss=0;for(int a:fixedTail)miss+=!(a&f);P hit;for(int i=0;i<n;i++)hit[i]=bool(live[i]&f);
   categories.push_back(hit);quota.push_back(miss+h-20);
   if(h==20){categories.push_back(all&~hit);quota.push_back(1);}
 }
 for(int j=0;j<S;j++){categories.push_back(all&~col[j]);quota.push_back(h-11);}
#ifdef X_EIGHT
 array<int,S+3> base{};for(int k=S;k<S+3;k++)base[k]=1;
 for(int f:fixedTail)for(int x=f;x;x&=x-1)base[countr_zero(unsigned(x))]++;
 if(*max_element(base.begin(),base.end())>17)return false;
 for(int j=0;j<14;j++){int cap=17;
   categories.push_back(all&~col[j]);quota.push_back(h-cap+base[j]);}
 vector<XSet> xUnary(n);for(int i=0;i<n;i++){xUnary[i]=rooted.domain;for(int f:fixedTail)xUnary[i]=rooted.keep(live[i],f,xUnary[i]);}
 vector<XSet> branchRoot(h+1);branchRoot[0]=rooted.domain;
 V activeRows;
#endif
 vector<vector<P>> g(h+1,vector<P>(n));g[0]=g0;
 auto recur=[&](auto&&self,P active,int left,int depth)->bool{
   if(++totalNodes>capNodes)return true;
   for(int i=0;i<int(quota.size());i++)if(quota[i]>0&&(quota[i]>left||(active&categories[i]).count()<unsigned(quota[i])))return false;
   if(!left){
#ifdef X_EIGHT
     return rooted.canFinish(branchRoot[depth]);
#else
     return true;
#endif
   }if(active.count()<unsigned(left))return false;
   vector<P> classes;for(P rest=active;rest.any();){P eligible=rest,c;while(eligible.any()){
     auto j=eligible._Find_first();c[j]=true;eligible[j]=0;eligible&=~g[depth][j];}classes.push_back(c);rest&=~c;}
   for(int ci=int(classes.size())-1;ci>=left-1;ci--)for(P cl=classes[ci];cl.any();){
     auto j=cl._Find_first();cl[j]=0;active[j]=0;P next=active&g[depth][j];
     if(next.count()+1<unsigned(left))continue;
#ifdef X_EIGHT
     XSet rx=branchRoot[depth]&xUnary[j];for(int i:activeRows)rx=rooted.keep(live[i],live[j],rx);
     if(rx.count()<7)continue;branchRoot[depth+1]=rx;activeRows.push_back(j);
#endif
     for(size_t k=next._Find_first();k<256;k=next._Find_next(k))g[depth+1][k]=g[depth][k]&~block[j*n+k];
     for(int i=0;i<int(quota.size());i++)quota[i]-=categories[i][j];
     bool ok=self(self,next,left-1,depth+1);
#ifdef X_EIGHT
     activeRows.pop_back();
#endif
     for(int i=0;i<int(quota.size());i++)quota[i]+=categories[i][j];if(ok)return true;
   }return false;
 };return recur(recur,all,h,0);
}
#ifdef FOUR_SINGLE
bool fourthCell(const HSet& candidates){
 constexpr int ext=(1<<S)-1;TSet dpool=allT&~tsite[14];
 for(int i=0;i<int(fixedTail.size());i++)for(int j=0;j<i;j++)
   if(!((fixedTail[i]>>S)&(fixedTail[j]>>S)))dpool&=~forbid(fixedTail[i]&ext,fixedTail[j]&ext,dpool,tsite);
 if(dpool.count()<4)return false;
 array<HSet,455> keep;
 for(size_t i=dpool._Find_first();i<455;i=dpool._Find_next(i)){
    HSet options=candidates;
    for(int f:fixedTail)options&=~forbid(f&ext,T[i],options,hsite);
    if(options.count()<h){dpool[i]=false;continue;}keep[i]=options;
 }
 if(dpool.count()<4)return false;
 V chosen;
 auto solve=[&](auto&&self,TSet dom,HSet neigh,int left)->bool{
   if(++totalNodes>capNodes)return true;
   if(!left)return HExtension(neigh);
   while(dom.count()>=unsigned(left)){
     auto i=dom._Find_first();dom[i]=0;TSet next=dom&compatible[i];
     for(int j:chosen)next&=~Tbad[idx(i,j)];
     HSet pool=neigh&keep[i];if(next.count()+1<unsigned(left)||pool.count()<h)continue;
     chosen.push_back(i);fixedTail.push_back(T[i]|(8<<S));bool live=self(self,next,pool,left-1);
     fixedTail.pop_back();chosen.pop_back();if(live)return true;
   }return false;
 };return solve(solve,dpool,candidates,4);
}
#endif
bool testAxes(int ab,int ac,int bc,TSet cp,HSet hp,const V&A,const V&B){
 if(++totalNodes>capNodes)return true;
 for(int v:axes[ac].edges)for(int w:axes[bc].edges)cp&=~edgePair[v][w];
 if(cp.count()<unsigned(cGoal))return false;
 for(int e:axes[ac].edges)for(int t:B)hp&=~forbidH[e][t];
 for(int e:axes[bc].edges)for(int t:A)hp&=~forbidH[e][t];
 if(!necessary(hp,{}))return false;
 array<TSet,455> localT;array<HSet,455> localH;
 for(size_t j=cp._Find_first();j<455;j=cp._Find_next(j)){
   TSet ok=compatible[j];
   for(int e:axes[ac].edges)ok&=~forbidT[e][j];
   for(int e:axes[bc].edges)ok&=~forbidT[e][j];
   if((ok&cp).count()+1<unsigned(cGoal)){cp[j]=0;continue;}
   HSet pool=hp&usable[j];for(int e:axes[ab].edges)pool&=~forbidH[e][j];
   if(!necessary(pool,{int(j)})){cp[j]=0;continue;}
   localT[j]=ok;localH[j]=pool;
 }
 if(cp.count()<unsigned(cGoal))return false;
 fixedTail.clear();
 for(int v:A)fixedTail.push_back(T[v]|(1<<S));for(int v:B)fixedTail.push_back(T[v]|(2<<S));
 for(auto [t,mark]:array<pair<int,int>,3>{{{ab,3},{ac,5},{bc,6}}})for(int e:axes[t].edges)fixedTail.push_back(edges[e]|(mark<<S));
 int tripleSites=(1<<S)-1;
#ifdef ACTUAL18
 tripleSites&=~(1<<14);
#endif
#ifdef FAST_TRIPLE
 if(tripleRequired)for(int bit=tripleSites;bit;bit&=bit-1){
    int z=bit&-bit,row=(7<<S)|z;bool valid=true;
    for(int i=0;valid&&i<int(fixedTail.size());i++)for(int j=0;j<i;j++)if(sf(row,fixedTail[i],fixedTail[j])){valid=false;break;}
    if(!valid)tripleSites^=z;
 }
#endif
 auto choose=[&](auto&&self,TSet pool,HSet neigh,int left,int available)->bool{
   if(++totalNodes>capNodes)return true;
   if(tripleRequired&&!available)return false;
   if(!left){counts[4]++;
#ifdef FOUR_SINGLE
    assert(!tripleRequired);return fourthCell(neigh);
#endif
    if(!tripleRequired)return HExtension(neigh);
    for(int bits=available;bits;bits&=bits-1){
     int row=(7<<S)|(bits&-bits);bool good=true;
#ifndef FAST_TRIPLE
     for(int i=0;good&&i<(int)fixedTail.size();i++)for(int j=0;j<i;j++)if(sf(row,fixedTail[i],fixedTail[j])){good=false;break;}
#endif
     if(!good)continue;fixedTail.push_back(row);bool open=HExtension(neigh);fixedTail.pop_back();if(open)return true;
    }return false;}
   while(pool.count()>=unsigned(left)){
     auto j=pool._Find_first();pool[j]=0;HSet nh=neigh&localH[j];TSet next=pool&localT[j];
     if(next.count()+1<unsigned(left)||nh.count()<h)continue;
     for(int k:selected)next&=~Tbad[idx(j,k)];if(next.count()+1<unsigned(left))continue;
     int remaining=available;
#ifdef FAST_TRIPLE
     if(tripleRequired)for(int k:selected){int meet=T[j]&T[k];assert(meet);if(!(meet&(meet-1)))remaining&=~meet;}
     if(tripleRequired&&!remaining)continue;
#endif
     selected.push_back(j);fixedTail.push_back(T[j]|(4<<S));bool ok=necessary(nh,selected)&&self(self,next,nh,left-1,remaining);fixedTail.pop_back();selected.pop_back();if(ok)return true;
   }return false;
 };counts[3]++;return choose(choose,cp,hp,cGoal,tripleSites);
}
void marked(int id,const string& row){
 V A,B;F.clear();colors.clear();selected.clear();fill(counts,counts+6,0);totalNodes=0;
#ifdef ACTUAL18
 int support=0;istringstream occupancy(row);for(int t;occupancy>>t;)if(t>=0)support|=t;
 if(popcount(unsigned(support))>14){cout<<id<<" support result closed"<<endl;return;}
 auto compress=[&](int t){int result=0,position=0;for(int bits=support;bits;bits&=bits-1,position++)
     if(t&(bits&-bits))result|=1<<position;return result;};
#else
 auto compress=[](int t){return t;};
#endif
 istringstream in(row);bool b=false;for(int t;in>>t;){if(t<0){b=true;continue;}t=compress(t);if(t>=1<<S){cout<<id<<" support result closed"<<endl;return;}int j=tid[t];(b?B:A).push_back(j);F.push_back(j);colors.push_back(b);}
 TSet cp=allT,ba,bb;HSet hp=allH;for(int a:A){ba[a]=1;for(int b:B){bb[b]=1;cp&=~Tbad[idx(a,b)];hp&=~Hbad[idx(a,b)];}}
#ifdef ACTUAL18
 cp &= ~tsite[14];hp &= ~hsite[14];
#endif
 if(!necessary(hp,{})){cout<<id<<" prefilter result closed"<<endl;return;}
 for(size_t j=cp._Find_first();j<455;j=cp._Find_next(j)){HSet pool=hp;for(int t:F)pool&=~Hbad[idx(t,j)];
   if(!necessary(pool,{int(j)}))cp[j]=0;else usable[j]=pool;}
 if(cp.count()<unsigned(cGoal)){cout<<id<<" initial singles result closed"<<endl;return;}
 auto aa=possible(A),bbaxis=possible(B);V abaxis;set_intersection(aa.begin(),aa.end(),bbaxis.begin(),bbaxis.end(),back_inserter(abaxis));
 int fixedPoints=0;for(int j:F)fixedPoints|=T[j];
 V initial{0},axisMask(axes.size());for(int j=0;j<S;j++)if(!(fixedPoints>>j&1))initial.push_back(initial.back()|(1<<j));
 for(int i=0;i<int(axes.size());i++)for(int e:axes[i].edges)axisMask[i]|=edges[e];
 bool found=false;for(int ab:abaxis){if(axes[ab].edges.size()!=abEdges)continue;
   V acs,bcs;for(int ac:aa)if((axes[ac].edges.size()==leftEdges||axes[ac].edges.size()==rightEdges)&&seenAtCorner(ab,ac,ba))acs.push_back(ac);for(int bc:bbaxis)if((axes[bc].edges.size()==leftEdges||axes[bc].edges.size()==rightEdges)&&seenAtCorner(ab,bc,bb))bcs.push_back(bc);
   for(int ac:acs){for(int bc:bcs){if(min(axes[ac].edges.size(),axes[bc].edges.size())!=rightEdges||max(axes[ac].edges.size(),axes[bc].edges.size())!=leftEdges)continue;int used=(axisMask[ab]|axisMask[ac]|axisMask[bc])&~fixedPoints;
 if(used!=initial[popcount(unsigned(used))])continue;
#ifdef ACTUAL18
 if(used&(1<<14))continue;
#endif
 ++counts[2];if(testAxes(ab,ac,bc,cp,hp,A,B)){found=true;break;}}if(found)break;}if(found)break;
 }
 cout<<id<<" common triangles "<<abaxis.size()<<" arrangements "<<counts[2]<<" surviving "<<counts[3]<<" terminals "<<counts[4]<<" nodes "<<totalNodes<<" result "<<(totalNodes>capNodes?"budget":found?"relaxed":"closed")<<endl;
}
#ifndef EMBED_SHIFT_ONE
int main(int argc,char**argv){
 if(argc!=9)return 2;abEdges=stoi(argv[7]);tripleRequired=stoi(argv[8]);leftEdges=stoi(argv[5]);rightEdges=stoi(argv[6]);assert(leftEdges<=3&&rightEdges<=leftEdges);trianglesInit();int a=stoi(argv[1]),b=stoi(argv[2]);cGoal=stoi(argv[3]);capNodes=stoll(argv[4]);
 ifstream in("pair_portfolio_"+to_string(a)+"_"+to_string(b)+".txt");if(!in)return 3;vector<string> book;for(string l;getline(in,l);)book.push_back(l);
 for(int id;cin>>id;)marked(id,book.at(id));
}
#endif
