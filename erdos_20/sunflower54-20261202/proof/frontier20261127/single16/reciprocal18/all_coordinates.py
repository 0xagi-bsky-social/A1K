"""Expose also the unused coordinates of the second star and enforce a common degree at all pairs."""
from driver import here,board,raw,repl,compile
s=(here/'marked_reciprocal18.hpp').read_text()
s=repl(s,'    bool complete(const Template& h,int u,const std::array<int,V>& map) const {','''    using Physical=std::array<short,16>;
    std::vector<std::array<Physical,7>> degreeWeight;
    Physical endpoint[17][17][17][17];
    int volume=0,totalFloor=0;
    bool complete(const Template& h,int u,const std::array<int,V>& map) const {
        std::array<int,17> sites{};unsigned free=(1u<<17)-1;free^=1u<<qsite;
        for(int x=0;x<h.span;x++)if(x!=u){sites[x]=std::countr_zero(unsigned(map[x]));free^=map[x];}
        for(int x=h.span;x<17;x++){assert(free);int b=free&-free;free^=b;sites[x]=std::countr_zero(unsigned(b));}
        assert(!free);
        std::array<Physical,17> ag;
        for(auto& v:ag)v.fill(2000);
        for(int x=0;x<17;x++)if(x!=u)for(int z=0;z<x;z++)if(z!=u){
            int s=sites[x],t=sites[z];
            if(!(image[x][z][t]&(1u<<s)))return false;
            for(int d=8;d<=15;d++){
                ag[x][d]=std::min(ag[x][d],endpoint[x][z][s][t][d]);
                ag[z][d]=std::min(ag[z][d],endpoint[z][x][t][s][d]);}
        }
        // Each chosen ordinary point has one physical degree across all fifteen comparisons.
        // Its reward must therefore lie below the minimum of the corresponding pointwise bounds.
        std::array<int,241> dp,nxt;dp.fill(-50000);dp[0]=0;int count=0;
        for(int x=0;x<17;x++)if(x!=u){
            nxt.fill(-50000);
            for(int t=8*count;t<=15*count&&t<=volume;t++)if(dp[t]>=0)for(int d=8;d<=15;d++)if(ag[x][d]>=0)
                nxt[t+d]=std::max(nxt[t+d],dp[t]+ag[x][d]);
            dp=nxt;count++;
        }
        if(dp[volume]<totalFloor)return false;''')
s=repl(s,'values.resize(catalog.kinds*catalog.kinds);','degreeWeight.resize(catalog.kinds*catalog.kinds);for(auto& v:degreeWeight)for(auto& a:v)a.fill(-1);values.resize(catalog.kinds*catalog.kinds);')
s=repl(s,'auto& v=values.at(a*catalog.kinds+b).at(g);','degreeWeight.at(a*catalog.kinds+b).at(g).at(d)=w;\n            auto& v=values.at(a*catalog.kinds+b).at(g);')
s=repl(s,'int deficit=(V-2)*upper-(4*N-D-h.d),C=','volume=4*N-D-h.d;totalFloor=requiredWeight(N,MATE_CAP)-firstWeight-secondWeight;\n        int deficit=(V-2)*upper-(4*N-D-h.d),C=')
s=repl(s,'for(int x=0;x<h.span;x++)if(x!=u)for(int z=0;z<x;z++)if(z!=u){','for(int x=0;x<17;x++)if(x!=u)for(int z=0;z<x;z++)if(z!=u){')
s=repl(s,'Reward ltop,rtop;','auto& ep=endpoint[x][z][s][t];auto& eq=endpoint[z][x][t][s];ep.fill(-1);eq.fill(-1);\n                Reward ltop,rtop;')
s=repl(s,'                    for(int j=0;j<4;j++){ltop[j]=','''                    for(int k=8;k<=upper;k++){
                        ep[k]=std::max(ep[k],degreeWeight[a*catalog.kinds+b][g][k]);
                        eq[k]=std::max(eq[k],degreeWeight[c*catalog.kinds+d][g][k]);}
                    for(int j=0;j<4;j++){ltop[j]=''')
f=here/'all_sites.hpp';f.write_text(s)
s=(here/'precise12.cpp').read_text();s=repl(s,'#include "marked_reciprocal18.hpp"','#include "all_sites.hpp"')
flags='BOARD_SIZE=18 EXACT_TAIL ROOT_ORBITS SELECT_LABELS THIRD_STAR UNIVERSAL_FLAGS PARTIAL_PRICES SECOND_ORBITS FAST_CAPACITY RELAX_LAST_DP DONOR_SELECTION FAST_COLORS FAST_SIGNATURES ROLE_PRICES NEW_EDGE_CEILINGS COMPACT_ORBITS MATE_CORE FAST_TAIL_COUNTS DYNAMIC_TAIL LOCAL_SHORE12 ALL_TWELVE_CLOSED TRACK_SHORE_PRICES SEGMENT_JOURNAL GENERAL_RECIPROCAL RECIPROCAL_PRICES ROOT_EDGE_SCORES SECOND_EDGE_SCORES PARTNER12'.split()
f=here/'complete12.cpp';f.write_text(s);compile(f,flags)
z=(here/'precise_search.py').read_text().replace("exe=here/'precise12'","exe=here/'complete12'");(here/'complete_search.py').write_text(z)
