// The common marked pair must lie in the full P10 side of the Q8 eighteen-star.
#define main archived_adjacent_main
#include "../../frontier20261107/research/target56/two_large_roots/adjacent_fast.cpp"
#undef main
#include <cstdint>
using Word=std::uint64_t;
long long placements[2]{},retained[2]{};int maxTotal[2]{};
void judge(int board,int ori,int n,const Rows& secondFar,int N){
    Rows P=nearPure,Q=nearPure;P.insert(P.end(),firstFar.begin(),firstFar.end());Q.insert(Q.end(),secondFar.begin(),secondFar.end());array<Rows,16> allowed;
    auto visit=[&](Mask t){Mask bad=0;for(int i=0;i<15;++i){Mask u=P[i]&t;for(auto s:Q)if((P[i]&s)==u&&(s&t)==u){bad|=1u<<i;break;}}
        if(!bad){for(auto &x:allowed)x.push_back(t);}else if(cardinal(bad)==1)allowed[1+__builtin_ctz(bad)].push_back(t);
    };
    visit(0);for(int i=0;i<n;++i){Mask a=1u<<i;visit(a);for(int j=0;j<i;++j){Mask b=a|(1u<<j);visit(b);for(int k=0;k<j;++k){Mask c=b|(1u<<k);visit(c);for(int h=0;h<k;++h)visit(c|(1u<<h));}}}
    for(int ip=0;ip<=15;++ip){Rows keep[2]={P,Q};if(ip)keep[0].erase(keep[0].begin()+ip-1);int rooted=keep[0].size()+keep[1].size()+shared.size();threshold=N-rooted;int upper=0;for(auto s:allowed[ip])upper+=fiber(s,keep,shared);if(upper>=threshold)upper=packing(allowed[ip],keep,shared,upper);
        int z=ip>0;++placements[z];maxTotal[z]=max(maxTotal[z],rooted+upper);if(upper>=threshold){++retained[z];cout<<"open "<<board<<' '<<ori<<' '<<ip<<' '<<upper<<'\n';}
    }
}
int main(int argc,char**argv){if(argc!=4)return 2;int N=atoi(argv[3]);Rows f=apply(Block{20,0,1,2,3,4});for(auto r:f)if(r&(1u<<20))shared.push_back(r^(1u<<20));else nearPure.push_back(r);firstFar=apply(Block{5,6,7,8,9,10});ifstream si(argv[2]);vector<Word> orientations;Word w;while(si>>w)orientations.push_back(w);if(orientations.size()!=210)return 3;ifstream in(argv[1]);int n,id=0;array<int,7>b;
    while(in>>n){for(int&k:b)in>>k;Rows tr;for(int i=0;i<7;++i)for(int j=i+1;j<7;++j)for(int k=j+1;k<7;++k)tr.push_back((1u<<b[i])|(1u<<b[j])|(1u<<b[k]));for(int j=0;j<(int)orientations.size();++j){Rows chosen;for(Word m=orientations[j];m;m&=m-1)chosen.push_back(tr[__builtin_ctzll(m)]);judge(id,j,n,chosen,N);}++id;}
    cout<<"summary boards "<<id<<" orientations "<<orientations.size()<<" placements "<<placements[0]<<' '<<placements[1]<<" max_total "<<maxTotal[0]<<' '<<maxTotal[1]<<" open_at_"<<N<<' '<<retained[0]<<' '<<retained[1]<<'\n';
}
