// All cyclic class systems of a 53-vertex remainder with limited shortage below degree 19.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
using namespace std;
using V=array<int,23>;
struct Finder{
 int n,k,h,room,D; V e{},b{}; long long all=0,count=0; ofstream& out;
 bool canonical(){
    for(int s=0;s<h;s++)for(int dir:{-1,1})for(int j=0;j<h;j++){
        int v=e[(s+dir*j+h)%h];if(v<e[j])return false;if(v>e[j])break;}
    return true;
 }
 void gen(int j,int sum,int excess){
    if(sum<0||excess>room||sum>h-j+room-excess)return;
    if(j<h){for(int v=0;v<=min(sum,1+room-excess);v++){e[j]=v;gen(j+1,sum-v,excess+max(0,v-1));}return;}
    if(sum)return;int used=0,cost=0;
    for(int i=0;i<h;i++){
      b[i]=60-n-e[i]-e[(i+k)%h]-e[(i+h-k)%h];if(b[i]<1)return;
      used+=b[i]*max(0,e[i]-1);cost+=b[i]*e[i];}
    if(used>room||cost>38-D+2*(room+1))return;
    all++;if(!canonical())return;
    out<<k;for(int i=0;i<h;i++)out<<" "<<e[i];for(int i=0;i<h;i++)out<<" "<<b[i];out<<"\n";count++;
 }
};
int main(int argc,char**argv){
 if(argc!=5)return 2;int n=stoi(argv[1]),room=stoi(argv[2]),D=stoi(argv[3]);ofstream out(argv[4]);
 for(int k=1;(57-n)*k<=19+room;k++){
  int s=(60-n)*k-20;if(s<0)continue;
  Finder f{n,k,3*k-1,room,D,{},{},0,0,out};f.gen(0,s,0);
  cout<<n<<" room "<<room<<" k "<<k<<" labelled "<<f.all<<" orbits "<<f.count<<endl;
 }
}
