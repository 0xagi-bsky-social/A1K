#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;constexpr int V=18;int pop(int x){return popcount(unsigned(x));}vector<int> verts(int m){vector<int>v;for(;m;m&=m-1)v.push_back(countr_zero(unsigned(m)));return v;}struct Template{int d,span;vector<int>f;};
#include "third_star.hpp"
using Vec=vector<int>;using S=ThirdStars::Slice;using U=uint64_t;using M=array<int,17>;using A=array<S,17>;
void slices(const Vec& K,int at,A& links,M& common){for(int r:K){if(r>>at&1){int e=r^(1<<at);for(int y:verts(e))common[y]|=e^(1<<y);}else for(int y:verts(r))links[y].add(r^(1<<y));}}
bool matching(Vec masks){sort(masks.begin(),masks.end(),[](int x,int y){return pop(x)<pop(y);});M owner;owner.fill(-1);int seen=0;auto aug=[&](auto&& rec,int x)->bool{for(int y:verts(masks[x]&~seen)){if(seen>>y&1)continue;seen|=1<<y;if(owner[y]<0||rec(rec,owner[y])){owner[y]=x;return true;}}return false;};for(int x=0;x<int(masks.size());x++){seen=0;if(!aug(aug,x))return false;}return true;}
int main(int argc,char**argv){assert(argc==5);ifstream links(argv[1]),words(argv[2]),table(argv[3]),cases(argv[4]);assert(links&&words&&table&&cases);vector<Vec> low,peak;for(string l;getline(links,l);){istringstream in(l);int d;in>>d;if(d!=7&&d!=16)continue;Vec a(d);for(int& v:a)in>>v;(d==7?low:peak).push_back(a);}set<pair<int,U>> possible;int w,d,price,b1,b2;U key;while(table>>w>>key>>d>>price>>b1>>b2)possible.emplace(w,key);Vec sevenMasks;for(string l;getline(cases,l);){istringstream f(l.substr(l.find('|')+1));int m=0,x;while(f>>x)m|=1<<x;sevenMasks.push_back(m);}
map<int,array<int,3>> n;for(string l;getline(words,l);){istringstream in(l);int id,shape,u;in>>id>>shape>>u;Vec word;while(in>>w)word.push_back(w);auto& k=peak.at(32);auto& h=low.at(shape);int sevens=sevenMasks.at(id),q=countr_zero(unsigned(sevens));A pSide{},qSide{};M pCommon{},qCommon{};slices(k,q,pSide,pCommon);slices(h,u,qSide,qCommon);Vec masks;for(int z=0;z<int(word.size());z++)if(z!=u){int m=0;for(int x=0;x<17;x++)if(!(sevens>>x&1)&&possible.count({word[z],ThirdStars::partial(pSide[x],qSide[z],pCommon[x],qCommon[z])}))m|=1<<x;masks.push_back(m);}n[id][0]++;if(find(masks.begin(),masks.end(),0)!=masks.end())continue;n[id][1]++;n[id][2]+=matching(masks);}
for(auto [i,c]:n)cout<<i<<" patterns "<<c[0]<<" individual "<<c[1]<<" injective "<<c[2]<<endl;}
