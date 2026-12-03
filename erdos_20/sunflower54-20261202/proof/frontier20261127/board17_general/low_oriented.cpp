// Literal simultaneous corner data of a row with one site of degree 3..6.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Row=array<int,7>;
int main(int argc,char**argv){
    if(argc!=2)return 2;ifstream in(argv[1]);if(!in)return 3;
    int d,x,y,z,id=0;map<array<int,3>,vector<pair<int,int>>> tags;
    while(in>>d>>x>>y>>z){if(d<=14)tags[{x,y,z}].push_back({d,id});++id;}
    set<Row> all;
    for(int mask=0;mask<16;mask++)for(int word=0;word<4096;word++){
        array<int,4> h{},fixed{};int edge[4][4]{},g=0,k=0,ht=popcount(unsigned(mask));
        for(int i=0;i<4;i++)h[i]=mask>>i&1;
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
            int e=(word>>(2*k++))&3;edge[i][j]=edge[j][i]=e;g+=e;
        }
        vector<pair<int,int>> choices[4];
        for(int i=0;i<4;i++){
            array<int,3> sig{};int n=0;fixed[i]=1+ht-h[i];
            for(int j=0;j<4;j++)if(j!=i){sig[n++]=4*h[j]+edge[i][j];fixed[i]+=edge[i][j];}
            sort(sig.begin(),sig.end());
            for(auto [deg,tag]:tags[sig])if(fixed[i]<=deg&&deg-fixed[i]<=10&&(i?deg>=7:(deg>=3&&deg<=6)))choices[i].push_back({deg,tag});
        }
        for(auto [a,A]:choices[0])for(auto [b,B]:choices[1])for(auto [c,C]:choices[2])for(auto [e,E]:choices[3]){
            int dis=59+2*ht+g-a-b-c-e;if(dis<0||dis>20)continue;
            array<pair<int,int>,3> hi{{{B,1+ht-h[0]-h[1]+edge[0][1]},{C,1+ht-h[0]-h[2]+edge[0][2]},{E,1+ht-h[0]-h[3]+edge[0][3]}}};
            sort(hi.begin(),hi.end());Row r{A};for(int j=0;j<3;j++){r[1+2*j]=hi[j].first;r[2+2*j]=hi[j].second;}all.insert(r);
        }
    }
    for(auto& r:all){for(int a:r)cout<<a<<' ';cout<<'\n';}
    cerr<<all.size()<<" oriented low-row signatures"<<endl;
}
