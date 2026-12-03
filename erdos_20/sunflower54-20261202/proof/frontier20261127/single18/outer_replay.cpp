// Independent named-trace mass, including the empty trace, for a pair of marked stars.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Mask=uint32_t;using Word=uint64_t;
int main(int argc,char**argv){
    if(argc!=5)return 2;
    vector<Mask> fixed;vector<Word> design;Mask t;Word u0;
    ifstream f(argv[1]);while(f>>t)fixed.push_back(t);
    ifstream o(argv[2]);while(o>>u0)design.push_back(u0);
    if(fixed.size()!=18||design.empty())return 3;
    int w=stoi(argv[4]),n,id=0;ifstream in(argv[3]);
    while(in>>n){
        vector<int> centers(w);for(int&v:centers)in>>v;vector<Mask> faces;
        for(int i=0;i<w;i++)for(int j=i+1;j<w;j++)for(int k=j+1;k<w;k++)
            faces.push_back((1u<<centers[i])|(1u<<centers[j])|(1u<<centers[k]));
        struct Trial{Mask t;Word bad,contains;int capacity;};
        vector<Trial> permitted;
        for(Mask t=0;t<(1u<<n);t++){
            int k=popcount(t);if(k>4)continue;Word bad=0,contains=0;
            int cap=k==4?1:k==3?2:k==2?6:k==1?15:1000;
            if(k>0&&k<4)for(Mask r:fixed)cap-=((r&t)==t);
            if(cap<=0)continue;
            for(int j=0;j<(int)faces.size();j++){
                Mask h=faces[j]&t;
                if(h==t)contains|=1ull<<j;
                for(Mask x:fixed)if((x&t)==h&&(x&faces[j])==h){bad|=1ull<<j;break;}
            }
            permitted.push_back({t,bad,contains,cap});
        }
        for(int s=0;s<(int)design.size();s++){
            const Word d=design[s]; vector<pair<Mask,int>> coord;int total=0;bool empty=false;
            for(auto [t,bad,contains,c]:permitted){
                if(d&bad)continue;
                if(t==0){empty=true;break;}
                if(popcount(t)<4)c-=popcount(d&contains);
                if(c>0){coord.emplace_back(t,c);total+=c;}
            }
            if(empty){cout<<"clique "<<id<<' '<<s<<'\n';continue;}
            if(total>=22){cout<<id<<' '<<s<<' '<<total;for(auto [t,c]:coord)cout<<' '<<t<<' '<<c;cout<<'\n';}
        }
        id++;
    }
    cerr<<"boards "<<id<<" orientations "<<design.size()<<'\n';
}
