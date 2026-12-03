// Reconstruct every labeled Q8-leaf placement and every exterior trace directly.
#include <algorithm>
#include <bit>
#include <iostream>
#include <vector>
using M=unsigned;
bool sunflower(M a,M b,M c) { return (a&b)==(a&c) && (b&c)==(a&c); }
int main() {
    std::vector<M> star; M item;
    constexpr M p=1u<<20, used=(1u<<12)-1;
    while(std::cin >> item) star.push_back(item|p);
    if(star.size()!=17) return 1;
    unsigned long charts=0,internal=0,forbidden=0,intersecting=0,simple=0,cliques=0;
    for(int qi=0;qi<12;qi++) {
        M q=1u<<qi;
        M side=q<64 ? 63u:used^63u;
        for(M through:star) if(through&q) {
            M centers=through^p^q;
            M pool=used^q^centers;
            for(M old=pool;;old=(old-1)&pool) {
                int size=std::popcount(old);
                if(size<=4) {
                    M auxiliaries=old|(((1u<<(4-size))-1)<<12);
                    for(M ls=auxiliaries;ls;ls&=ls-1) {
                        ++charts;
                        M leaf=ls&-ls, triangle=auxiliaries^leaf;
                        std::vector<M> qfree={centers|leaf|q};
                        for(M cc=centers;cc;cc&=cc-1)
                            for(M tt=triangle;tt;tt&=tt-1)
                                qfree.push_back(q|(cc&-cc)|(triangle^(tt&-tt)));
                        bool bad=false;
                        for(M a:qfree) if((a&side)==a) bad=true;
                        if(bad){++internal;continue;}
                        std::vector<M> fixed=star; fixed.insert(fixed.end(),qfree.begin(),qfree.end());
                        for(unsigned i=0;!bad&&i<fixed.size();++i)
                            for(unsigned j=0;!bad&&j<i;++j)
                                for(unsigned k=0;!bad&&k<j;++k)
                                    if(sunflower(fixed[i],fixed[j],fixed[k]))bad=true;
                        if(bad){++forbidden;continue;}
                        int common=0; for(M a:star) common+=bool(a&q);
                        const int target=24+common;
                        bool clique=true;
                        for(M a:fixed)for(M b:fixed)if(!(a&b))clique=false;
                        if(clique){++intersecting;continue;}
                        M named=(used|auxiliaries)^q;
                        std::vector<M> permitted; int total=0;
                        for(M t=named;t;t=(t-1)&named) {
                            int k=std::popcount(t);if(k>4)continue;
                            if(k==4&&((t&63)==t||(t&(used^63u))==t))continue;
                            bool good=true;
                            for(M a:star) if(!(a&q))for(M b:qfree) if(sunflower(a,b,t))good=false;
                            if(!good)continue;
                            int cap=(k==4?1:k==3?2:k==2?6:14);
                            if(k<4) for(M a:fixed) cap-=((a&t)==t);
                            if(cap>0){total+=cap;permitted.push_back(t);}
                        }
                        if(total<target) {++simple;continue;}
                        for(M a:permitted) for(M b:permitted) if(!(a&b)) {
                            bool separate=false;
                            for(M r:fixed)if(!(r&(a|b)))separate=true;
                            if(!separate) {std::cerr<<"unresolved\n";return 2;}
                        }
                        if(target<=20)return 3;
                        ++cliques;
                    }
                }
                if(!old) break;
            }
        }
    }
    std::cout<<"all labeled center and original-auxiliary choices "<<charts
        <<" internal foursets "<<internal<<" fixed sunflowers "<<forbidden
        <<" intersecting fixed "<<intersecting<<" total capacity "<<simple
        <<" pairwise-intersecting exterior "<<cliques<<" unresolved 0\n";
    if(charts!=internal+forbidden+intersecting+simple+cliques)return 4;
}
