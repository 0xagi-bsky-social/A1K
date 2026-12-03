// Upper bounds conditional on pT and qT for every triple of a specified physical link K.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
using Mask=unsigned;
struct Trace{Mask sites;int limit;};
int main(int argc,char**argv){
 assert(argc==5);ifstream in(argv[1]);int k=stoi(argv[2]),m=stoi(argv[3]);ofstream out(argv[4]);assert(in&&out);
 int root=0,dead=0,maximum=0;array<int,201> hist{};
 for(string line;getline(in,line);){
    istringstream stream(line);int d;stream>>d;if(d!=k)continue;
    vector<Mask>K;Mask t,W=0;while(stream>>t){K.push_back(t);W|=t;}assert(int(K.size())==k);
    if(popcount(W)>16){out<<root++<<" outside\n";dead++;continue;}
    vector<int> point(1u<<bit_width(W));for(Mask x=W;x;x&=x-1){Mask b=x&-x;for(auto e:K)point[b]+=bool(e&b);}
    vector<pair<Mask,Mask>> blockers;for(int i=0;i<k;i++)for(int j=0;j<i;j++)blockers.push_back({K[i]&K[j],K[i]^K[j]});
    vector<Trace> valid;for(Mask S=W;S;S=(S-1)&W){
        int sz=popcount(S);if(sz>4)continue;
        if(find(K.begin(),K.end(),S)!=K.end())continue;
        if(any_of(blockers.begin(),blockers.end(),[&](auto pr){return (pr.first&S)==pr.first&&!(pr.second&S);}))continue;
        int through=0;for(Mask A:K)through+=((S&A)==S);
        int limit=sz==1?m-2*through:sz==2?6-2*through:sz==3?2:1;
        if(through)limit=min(limit,sz==1?10:sz==2?3:sz==3?1:1);
        assert(limit>=0);if(limit)valid.push_back({S,limit});
    }
    int cap=200;
    for(Mask T:K){
        int dis=0;for(auto A:K)dis+=!(A&T);
        for(Mask C=T;;C=(C-1)&T){
            // Remaining F rows through p, missing pT, and the others. C charges
            // some of the last group to residual single-site multiplicities.
            int bound=2*k+(m-k)+(20-dis);
            for(Mask j=C;j;j&=j-1)bound+=m-2*point[j&-j];
            for(auto t:valid)if((t.sites&T)&&!(t.sites&C))bound+=t.limit;
            cap=min(cap,bound);if(C==0)break;
        }
    }
    ++hist.at(cap);maximum=max(maximum,cap);dead+=cap<55;out<<root++<<' '<<cap<<' '<<valid.size()<<'\n';
 }
 cout<<"k "<<k<<" m "<<m<<" classes "<<root<<" excluded "<<dead<<" retained "<<root-dead<<" ceiling "<<maximum<<'\n';
 for(int i=0;i<=maximum;i++)if(hist[i])cout<<i<<' '<<hist[i]<<'\n';
}
