// Literal intersection of a complete point link with the complement of a four-set.
#include <algorithm>
#include <array>
#include <bit>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using M=unsigned;
using Block=array<int,8>;
int main(int argc,char**argv){
    if(argc!=3&&argc!=4)return 1;
    const auto root=filesystem::absolute(argv[1]).lexically_normal();
    const int v=stoi(argv[2]),n=v-1;
    const bool nineteen=argc==4&&std::string(argv[3])=="nineteen";
    if(v<16||v>18||(argc==4&&!nineteen))return 2;
    vector<M> roots;
    for(M z=0;z<(1u<<n);z++)if(popcount(z)==4)roots.push_back(z);
    set<Block> points,corners;
    for(int d=6;d<=16;d++){
        auto file=d<=9?root/("all_low_"+to_string(d)+".txt"):root.parent_path()/"stars"/("eligible_"+to_string(d)+".txt");
        ifstream reader(file);if(!reader)return 3;string line;
        while(getline(reader,line)){
            stringstream ss(line);vector<M> f;M a;while(ss>>a)f.push_back(a);
            int span=bit_width(*max_element(f.begin(),f.end()));if(span>n)continue;
            array<M,16> dis{},two{};int edges=0,thirds=0,high=0;
            for(int i=0;i<d;i++)for(int j=0;j<d;j++)if(i!=j){
                int t=popcount(f[i]&f[j]);
                if(!t){dis[i]|=1u<<j;edges++;}
                if(t==2){two[i]|=1u<<j;thirds++;}
            }
            for(int i=0;i<d;i++)high=max(high,popcount(dis[i]));
            if((d==9&&!edges)||(d>=15&&high!=8))continue;
            const int W=3*d*d+3*edges-thirds;
            for(int i=0;i<d;i++){
                int s=popcount(dis[i]),t=popcount(two[i]);
                corners.insert({d,0,W,0,0,s,t,0});
            }
            vector<bool> tested(1u<<d);
            for(M r:roots){
                M extra=r>>span;if(extra!=(1u<<popcount(extra))-1)continue;
                M sh=0;for(int i=0;i<d;i++)if(!(f[i]&r))sh|=1u<<i;
                if(tested[sh])continue;tested[sh]=true;
                int h=popcount(sh);if(!nineteen&&(h>10||(d>=15&&h>8)))continue;
                int eH=0,tH=0,ec=0,tc=0;
                for(M z=sh;z;z&=z-1){
                    int i=countr_zero(z);
                    eH+=popcount(dis[i]&sh);tH+=popcount(two[i]&sh);
                    ec+=popcount(dis[i]&~sh);tc+=popcount(two[i]&~sh);
                }
                int WH=3*h*h+3*eH-tH;
                int cross=3*h*(d-h)+3*ec-tc;
                points.insert({d,h,W,WH,cross,0,0,span});
            }
        }
    }
    for(auto& x:points){cout<<'P';for(auto z:x)cout<<' '<<z;cout<<'\n';}
    for(auto& x:corners){cout<<'R';for(auto z:x)cout<<' '<<z;cout<<'\n';}
    cerr<<"support "<<v<<" shore-point projections "<<points.size()<<" marked corner signatures "<<corners.size()<<'\n';
}
