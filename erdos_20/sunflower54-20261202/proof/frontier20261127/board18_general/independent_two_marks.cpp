#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;
int main(){ifstream in("all_links.txt");for(string l;getline(in,l);){istringstream s(l);int d;s>>d;if(d<8||d>15)continue;
 vector<int> f;int used=0;for(int t;s>>t;){f.push_back(t);used|=t;}int span=bit_width(unsigned(used));if(span>17)continue;
 int w=0;for(int r:f){int u=0,h=0;for(int e:f){u+=!(r&e);h+=popcount(unsigned(r&e))==2;}w+=3*(d+u)-h;}
 vector<int> marks;
 for(int j=0;j<span;j++){int slot=0;vector<int> common;for(int k=0;k<d;k++)if(f[k]>>j&1){slot|=1<<k;common.push_back(f[k]^(1<<j));}
  if(common.size()==2 && !(common[0]&common[1]))marks.push_back(slot);
 }
 int cap=0;auto rec=[&](auto&& self,int start,int slots,int n)->void{cap=max(cap,n);for(int i=start;i<(int)marks.size();i++)if(!(slots&marks[i]))self(self,i+1,slots|marks[i],n+1);};
 rec(rec,0,0,0);cout<<d<<' '<<span<<' '<<w<<' '<<cap<<'\n';
}}
