// Four feasible physical corners first, reconstructing the four triple cells and six pair cells.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
struct Corner{int id,d,u,r,s,b,tag;};
int main(int argc,char**argv){
 if(argc<4)return 2;ifstream f(argv[1]);ofstream out(argv[2]);string l;set<int>tagset;array<int,15>ns{};
 for(int i=3;i<argc;++i)++ns[stoi(argv[i])];while(getline(f,l)){istringstream is(l);int d,w,v;is>>d>>w;while(is>>v)tagset.insert(v);}
 vector<Corner> T;for(int v:tagset){int d=v/32/100,u=(v/2)%16,B=(v/32)%100,r=3*(d+u)-B,s=d-1-u-r;T.push_back({v,d,u,r,s,B,v%2});}
 set<array<int,4>> rows;array<int,4>label{};array<int,15>left=ns;
 auto quartet=[&](auto&&self,int pos,int start,int near)->void{
  if(pos<4){for(int j=start;j<(int)T.size();++j){auto x=T[j];if(!left[x.d]||(pos&&x.tag!=near))continue;label[pos]=j;--left[x.d];self(self,pos+1,j,x.tag);++left[x.d];}return;}
  int n9=0,B=0,R=0,usum=0,U[4],Q[4],miss[4];array<int,4>ids;
  for(int i=0;i<4;++i){auto x=T[label[i]];ids[i]=x.id;n9+=x.d==9;B+=x.b;R+=x.r;usum+=x.u;U[i]=x.u;Q[i]=x.s;if(x.r<0||x.s<0||x.u>10||(x.u==10&&x.s>6))return;}
  if(n9!=near || B%6 || R%3)return;int g=57-B/6;if(g<0||g>20)return;
  for(int i=0;i<4;++i){miss[i]=R/3-T[label[i]].r;if(miss[i]<0||miss[i]>1 || usum-U[i]+2*g>61)return;
   for(int j=0;j<4;++j)if(i!=j&&((U[i]>=9&&U[j]>=9)||(U[i]==10&&U[j]>=8)))return;}
  for(int x=0;x<=3;++x)for(int y=0;y<=3;++y){int z=Q[0]-x-y;if(z<0||z>3)continue;int doublew=Q[1]+Q[2]-Q[3]-x-y+z;if(doublew%2)continue;
   int w=doublew/2,m=Q[1]-x-w,n=Q[2]-y-w;if(min({w,m,n})<0||max({w,m,n})>3)continue;
   array<int,6> ps{x,y,z,w,m,n};int k=0;bool ok=true;
   for(int i=0;i<4;++i)for(int j=i+1;j<4;++j){if(1+R/3-miss[i]-miss[j]+ps[k]>6)ok=false;++k;}
   if(ok){rows.insert(ids);return;}
  }
 };
 quartet(quartet,0,0,0);for(auto r:rows)out<<r[0]<<' '<<r[1]<<' '<<r[2]<<' '<<r[3]<<'\n';
}
