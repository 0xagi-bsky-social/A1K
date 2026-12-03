#pragma once
#include "shore_environment.hpp"

// Fibres of the root itself have four equal candidate domains for singleton
// traces, six for pairs and four for triples. Every specified member except
// the root avoids all four root labels.
inline bool nineteen_root_capacity(ShoreEnvironment& pool,const ShoreEnvironment::Set& feasible,
                                   const std::vector<Mask>& fixed,int hidden){
    const Mask r=pool.root;
    const unsigned a=r&-r,b=(r^a)&-(r^a),c=(r^a^b)&-(r^a^b);
    std::array<int,4> sums{},sizes{};
    std::array<std::vector<Mask>,4> domains;
    for(int j=1;j<=3;j++){
        Mask trace=j==1?a:(j==2?a|b:a|b|c);
        auto D=feasible&pool.trace(r,trace);
        sizes[j]=D.count();
        for(auto i=D._Find_first();i<pool.Count;i=D._Find_next(i)){
            Mask body=pool.exterior[i]^trace;
            int prev=0;for(Mask x:fixed)prev+=(x&body)==body;
            int room=j==1?std::min(4,2-prev):(j==2?std::min(4,6-prev):std::min(4,16-prev));
            sums[j]+=std::max(0,room);
            if(j==1)domains[j].push_back(body);
        }
    }
    auto total=[&](int singles){
        int one=std::min(sums[1],4*singles);
        int two=std::min({sums[2],18,6*sizes[2]});
        int three=std::min({sums[3],4,4*sizes[3]});
        return one+std::min(12,two+three);
    };
    int cap=std::min(8,sizes[1]);
    if(total(cap)+hidden<37)return true;
    if(sizes[1]>52||total(6)+hidden>=37)return false;
    // A singleton fibre consists of intersecting, sunflower-free residual
    // triples. A bounded DFS only rejects after exhausting all choices.
    auto& bodies=domains[1];int n=bodies.size();std::vector<uint64_t> adj(n);
    for(int j=0;j<n;j++)for(int i=0;i<j;i++)if(bodies[j]&bodies[i]){
        adj[i]|=uint64_t(1)<<j;adj[j]|=uint64_t(1)<<i;
    }
    int wanted=cap;
    while(wanted>0&&total(wanted-1)+hidden>=37)wanted--;
    int nodes=0;std::vector<int> picked;
    auto can=[&](auto&& self,uint64_t cand,int left)->bool{
        if(!left)return true;if(std::popcount(cand)<left)return false;if(++nodes>180)return true;
        std::array<int,64> order,color;int cnt=0,cc=0;uint64_t unseen=cand;
        while(unseen){
            ++cc;uint64_t free=unseen;
            while(free){int v=std::countr_zero(free);uint64_t bit=uint64_t(1)<<v;
                free^=bit;unseen^=bit;order[cnt]=v;color[cnt++]=cc;free&=~adj[v];}
        }
        for(int j=cnt-1;j>=0;j--){
            if(color[j]<left)return false;int v=order[j];
            uint64_t next=cand&adj[v];cand^=uint64_t(1)<<v;
            for(int w:picked){
                Mask same=bodies[v]&bodies[w];
                for(uint64_t z=next;z;z&=z-1){int i=std::countr_zero(z);
                    if((bodies[i]&bodies[v])==same&&(bodies[i]&bodies[w])==same)
                        next&=~(uint64_t(1)<<i);}
            }
            picked.push_back(v);bool ok=self(self,next,left-1);picked.pop_back();if(ok)return true;
        }
        return false;
    };
    return !can(can,(uint64_t(1)<<n)-1,wanted);
}

inline bool nineteen_flow_deficit(ShoreEnvironment& pool,const ShoreEnvironment::Set& feasible,
                                  const std::vector<Mask>& fixed,const std::vector<Mask>& future,
                                  int left,int minimum) {
    // The root itself accounts for nineteen incidences into H. The other
    // thirty-seven outsiders pay the number of members of H they miss.
    unsigned r=pool.root,a=r&-r,b=(r^a)&-(r^a),c=(r^a^b)&-(r^a^b);
    std::array<std::array<int,20>,4> hist{};
    for(int j=1;j<=3;j++){
        Mask t=j==1?a:(j==2?a|b:a|b|c);auto D=feasible&pool.trace(r,t);
        for(auto idx=D._Find_first();idx<pool.Count;idx=D._Find_next(idx)){
            Mask u=pool.exterior[idx]^t;int old=0,missed=0,later=0;
            for(Mask row:fixed){old+=(row&u)==u;missed+=row!=r&&!(row&u);}
            for(Mask row:future)later+=!(row&u);
            int score=missed+std::min(left,later);
            int cap=j==1?2-old:(j==2?std::min(4,6-old):std::min(4,16-old));
            hist[j][score]+=std::max(0,cap);
        }
    }
    // Per root trace group, take the best scores without requiring the
    // maximizing labeled rows to be compatible. The resulting value is
    // an upper bound on any true choice of that many rows.
    std::array<std::array<int,33>,4> best;
    for(int j=1;j<=3;j++){
        best[j].fill(-100000);
        best[j][0]=0;
        int cnt=0,cap=j==1?32:j==2?12:4;
        for(int score=19;score>=0;score--)for(int m=0;m<hist[j][score]&&cnt<cap;m++){
            best[j][cnt+1]=best[j][cnt]+score;cnt++;
        }
    }
    for(int hidden=0;hidden<=pool.hidden;hidden++){
        const int base=19+hidden*(19-int(pool.star.size()));
        for(int t=0;t<=4;t++)for(int d=0;d+t<=12;d++){
            int singles=37-hidden-t-d;if(singles<0||singles>32)continue;
            if(base+best[1][singles]+best[2][d]+best[3][t]>=minimum)return false;
        }
    }
    return true;
}
