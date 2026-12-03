// Realize every single seven-star against the fixed maximum star and independent low sites.
#include <algorithm>
#include <array>
#include <cstdint>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;constexpr int V=18;using Vec=vector<int>;using Grade=array<int,10>;using T=array<int,3>;using U=uint64_t;int pop(int x){return popcount(unsigned(x));}Vec verts(int m){Vec v;for(;m;m&=m-1)v.push_back(countr_zero(unsigned(m)));return v;}
struct Template{int d,span;Vec f;};
#include "third_star.hpp"
#include "assignment_bounds.hpp"
struct Link {int span=0,w=0;Vec e;array<int,18> occ{};};
bool sf(int a,int b,int c){return (a&b)==(b&c)&&(a&c)==(a&b);}constexpr int PM=1<<17,full=PM-1;
using Modes=array<T,12>;const Modes modes{{{1,0,0},{0,1,0},{0,0,1},{1,2,2},{1,4,0},{1,0,4},{1,8,8},{1,1,1},{1,3,1},{1,1,3},{2,1,0},{2,0,1}}};
struct Scores{int px[10][12]{};};
int main(int argc,char**argv){assert(argc==8);ifstream links(argv[1]),roles(argv[2]),prices(argv[3]),histograms(argv[4]),todo(argv[5]);ofstream report(argv[6]),open(argv[7]);assert(links&&roles&&prices&&histograms&&todo&&report&&open);vector<Link> sevens,peaks;array<int,17> high{};
for(string l;getline(links,l);){istringstream f(l);int d;f>>d;if(d<7||d>16)continue;Link K;int z;while(f>>z)K.e.push_back(z);for(int r:K.e){K.span=max(K.span,int(bit_width(unsigned(r))));int c=3*d;for(int s:K.e)c+=3*!(r&s)-(pop(r&s)==2);K.w+=c;for(int x:verts(r))K.occ[x]+=c;}if(d==7)sevens.push_back(K);if(d==16)peaks.push_back(K);high[d]=max(high[d],K.w);}
unordered_map<U,Scores> keys;int k,d,w,b1,b2;U sig;while(roles>>k>>sig>>d>>w>>b1>>b2)if(!k&&d>=7){auto& sc=keys[sig];for(int j=0;j<int(modes.size());j++){auto [a,b,c]=modes[j];sc.px[d-7][j]=max(sc.px[d-7][j],1+a*w+b*b1+c*b2);}}
map<T,vector<Vec>> words;{ifstream in("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261202/fifteen/word16_cases.txt");assert(in);for(string l;getline(in,l);){istringstream f(l);T key;for(int& x:key)f>>x;Vec v;int z;while(f>>z)v.push_back(z);words[key].push_back(move(v));}}
array<unordered_map<U,Scores>,64> byWord;{ifstream in("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261202/fifteen/word_marks16.txt");assert(in);while(in>>k>>sig>>d>>w>>b1>>b2){assert(k>0&&k<64);auto& sc=byWord[k][sig];for(int j=0;j<int(modes.size());j++){auto [a,b,c]=modes[j];sc.px[d-7][j]=max(sc.px[d-7][j],1+a*w+b*b1+c*b2);}}}
vector<array<int,9>> pr;for(array<int,9> row;prices>>row[0];){for(int j=1;j<9;j++)prices>>row[j];if(row[1]==32)pr.push_back(row);}
set<int> allowedCases;int ix;while(todo>>ix)allowedCases.insert(ix);int root=32;auto& K=peaks.at(root);int id=-1;for(string line;getline(histograms,line);){id++;if(!allowedCases.count(id))continue;istringstream f(line);Grade H;for(int& j:H)f>>j;string sep;f>>sep;assert(sep=="|");int y7,seven=0;while(f>>y7)seven|=1<<y7;int y=countr_zero(unsigned(seven)),Q=1<<y,nL=H[0]+H[1]+H[2],Tlow=7*H[0]+8*H[1]+9*H[2];assert(Tlow<=55);set<int> admissible;for(auto& t:pr)if(t[2]==y){Grade need{};need[0]=1;for(int k=0;k<5;k++)need[k+5]=t[k+3];int top=t[8];bool good=true;for(int j=0;j<10;j++){if(H[j]<need[j])good=false;else top+=(H[j]-need[j])*high[j+7];}if(good&&top>=12228)admissible.insert(t[0]);}assert(!admissible.empty());
int shared=0;Vec pairs,fixed;array<ThirdStars::Slice,18> A;array<int,18> common{};for(int r:K.e){fixed.push_back(r|PM);if(r&Q){int t=r^Q;shared|=t;pairs.push_back(t);for(int x:verts(t))common[x]|=t^(1<<x);}else for(int x:verts(r))A[x].add(r^(1<<x));}
array<long long,10> stats{};for(int L=0;L<=full;L++)if((L&seven)==seven&&pop(L)==nL){int external=L>>K.span;if(external&(external+1))continue;bool comp=true;int hits=0;for(int e:K.e){if(pop(e&L)>1)comp=false;hits+=bool(e&L);}if(!comp||Tlow-hits>39)continue;stats[0]++;
for(int si:admissible){auto& P=sevens.at(si);if(P.span>18-nL)continue;for(int u=0;u<P.span;u++){auto itWords=words.find({id,si,u});if(itWords==words.end())continue;int src=0;Vec input;for(int r:P.e)if(r>>u&1){input.push_back(r^(1<<u));src|=input.back();}if(input.size()!=pairs.size()||pop(src)!=pop(shared))continue;
Vec names=verts(src);for(int x=0;x<P.span;x++)if(x!=u&&!(src>>x&1))names.push_back(x);array<int,18> image{};image[u]=PM;
auto recurse=[&](auto&& self,int at,int free){if(at==pop(src)){for(int e:input){int v=0;for(int j:verts(e))v|=image[j];if(find(pairs.begin(),pairs.end(),v)==pairs.end())return;}}
if(at<int(names.size())){int cand=at<pop(src)?free&shared:free;const int outside=cand&~((1<<K.span)-1);if(outside)cand&=~outside|(outside&-outside);for(int x:verts(cand)){image[names[at]]=1<<x;self(self,at+1,free^(1<<x));}return;}stats[1]++;
Vec extra;array<ThirdStars::Slice,18>B;for(int e:P.e)if(!(e>>u&1)){int r=0;for(int j:verts(e))r|=image[j];for(int x:verts(r))B[x].add(r^(1<<x));extra.push_back(r|Q);}
for(int a:extra){for(int i=0;i<16;i++)for(int j=0;j<i;j++)if(sf(a,fixed[i],fixed[j]))return;for(int b:extra)if(b<a)for(int r:fixed)if(sf(a,b,r))return;}stats[2]++;
array<U,18> keyed{};array<const Scores*,18> s{};for(int x=0;x<17;x++)if(x!=y){keyed[x]=ThirdStars::key(A[x],B[x],common[x]);auto it=keys.find(keyed[x]);if(it==keys.end())return;s[x]=&it->second;}stats[3]++;
for(auto& pattern:itWords->second){bool compatible=true;assert(int(pattern.size())==P.span);for(int a=0;a<P.span;a++)if(a!=u){int x=countr_zero(unsigned(image[a]));auto it=byWord[pattern[a]].find(keyed[x]);if(it==byWord[pattern[a]].end()){compatible=false;break;}s[x]=&it->second;}
if(!compatible)continue;stats[4]++;auto realizes=[&]()->bool{
int targetW=12228-P.w-K.w,targetFirst=3552-K.w-P.occ[u],targetLow=1554-P.w-K.occ[y];array<int,18> degreeMask{};
for(int x=0;x<17;x++)if(x!=y){for(int d=7;d<=15;d++)if(bool(L>>x&1)==(d<=9)&&bool(seven>>x&1)==(d==7)&&H[d-7]&&s[x]->px[d-7][0])degreeMask[x]|=1<<d;if(!degreeMask[x])return false;}
for(int j=0;j<int(modes.size());j++){auto [a,b,c]=modes[j];int target=a*targetW+b*targetFirst+c*targetLow;int mx[19][10];for(auto& row:mx)fill(row,row+10,-99999);mx[17][9]=0;mx[y][0]=0;int crude=0;
for(int x=0;x<17;x++)if(x!=y){int best=0;for(int d:verts(degreeMask[x])){int val=s[x]->px[d-7][j]-1;mx[x][d-7]=val;best=max(best,val);}crude+=best;}if(crude<target)return false;AssignmentBounds bound(Vec(18,1),H,mx);if(bound.optimum<target)return false;
for(int x=0;x<17;x++)if(x!=y){int mask=0;for(int d:verts(degreeMask[x]))if(mx[x][d-7]+bound.rest[x][d-7]>=target)mask|=1<<d;degreeMask[x]=mask;if(!mask)return false;}}
return true;}; if(!realizes())continue;stats[5]++;open<<id<<' '<<L<<' '<<si<<' '<<u;for(int j=0;j<P.span;j++)open<<' '<<countr_zero(unsigned(image[j]));open<<'\n';break;}};recurse(recurse,0,full^L);}}
}report<<id;for(int j=0;j<6;j++)report<<' '<<stats[j];report<<'\n';report.flush();open.flush();cout<<"case "<<id<<" low masks "<<stats[0]<<" physical "<<stats[1]<<" sunflower free "<<stats[2]<<" marks "<<stats[3]<<" degrees "<<stats[4]<<" prices "<<stats[5]<<endl;}
}
