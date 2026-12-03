// Graph degree floor and deficit ceiling from raw row and physical point-link files.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
int main(int argc,char**argv){
    assert(argc==4);ifstream tf(argv[1]),lf(argv[2]),rf(argv[3],ios::binary);assert(tf&&lf&&rf);
    vector<int> grade,score;int d,a,b,c;
    while(tf>>d>>a>>b>>c){int rep=a/4+b/4+c/4,u=d-1-rep-a%4-b%4-c%4;grade.push_back(d);score.push_back(3*(d+u)-rep);}
    array<array<int,21>,19> energy{};string line;
    while(getline(lf,line)){istringstream row(line);int span,w;row>>d>>span>>w;
        for(int sites:{17,18})if(span<sites)energy[sites][d]=max(energy[sites][d],w);}
    array<uint16_t,4> r;array<int,18> least;least.fill(100);
    while(rf.read(reinterpret_cast<char*>(r.data()),8)){
        int w=0;array<int,4> v;for(int i=0;i<4;++i){int t=r[i];w+=score.at(t);v[i]=grade[t];}
        assert(w%6==0);int g=56-w/6;sort(v.begin(),v.end());
        for(int m:{14,15,16,17}){
            int low=m==14?9:m==17?8:6;
            if(v[0]<low||v[3]>m||v[2]>=16||(m==17&&(count(v.begin(),v.end(),15)||count(v.begin(),v.end(),16))))continue;
            least[m]=min(least[m],g);
        }
    }
    for(int m:{14,15,16,17})for(int sites:{17,18}){
        array<int,221> best;best.fill(-1000000);best[m]=energy[sites][m];
        int high=m==17?14:m==16?15:m,low=m==14?9:m==17?8:6;
        for(int j=1;j<sites;++j){array<int,221> next;next.fill(-1000000);
            for(int t=0;t<=220;++t)for(int k=low;k<=high&&k+t<=220;++k)next[k+t]=max(next[k+t],best[t]+energy[sites][k]);
            best=next;}
        cout<<"maximum "<<m<<" sites "<<sites<<" raw minimum graph degree "<<least[m]<<" W upper "<<best[220]
            <<" even deficit ceiling "<<2*((best[220]-11880)/12)<<endl;
    }
}
