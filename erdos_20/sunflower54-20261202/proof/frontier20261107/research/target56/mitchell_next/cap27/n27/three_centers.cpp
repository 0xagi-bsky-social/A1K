#define main parity_unused
#include "../parity_boards.cpp"
#undef main
#include <cstdint>
#include <numeric>
using Star=array<unsigned char,8>;
struct Catalogue{Family rows;vector<Star> stars;};
bool single(const Family& fixed,unsigned t){
    for(unsigned i=0;i<fixed.size();i++){
        auto u=fixed[i]&t;if(popcount(u)>2)return false;
        for(unsigned j=0;j<i;j++)if((fixed[j]&t)==u&&(fixed[i]&fixed[j])==u)return false;
    }
    return true;
}
bool crossOk(unsigned x,unsigned y,const Family& fixed){
    auto u=x&y;if(popcount(u)>2)return false;
    return none_of(fixed.begin(),fixed.end(),[&](auto f){return (x&f)==u&&(y&f)==u;});
}
Catalogue makeStars(unsigned center,unsigned support,const Family& fixed){
    Catalogue cat;vector<int> id(1<<17,-1);
    for(unsigned m=support;m;m=(m-1)&support)if(popcount(m)==3&&single(fixed,center|m)){
        id[center|m]=cat.rows.size();cat.rows.push_back(center|m);
    }
    auto validWings=[&](unsigned s){
        vector<array<unsigned char,4>> ww;
        for(const Family& wing:parityWing(s,center)){
            array<unsigned char,4> ix;
            bool yes=true;
            for(int i=0;i<4;i++){int j=id[wing[i]];if(j<0){yes=false;break;}ix[i]=j;}
            if(yes)ww.push_back(ix);
        }
        return ww;
    };
    for(unsigned s=support;s;s=(s-1)&support){
        unsigned t=support^s;if(s>t||popcount(s)!=6)continue;
        auto left=validWings(s);if(left.empty())continue;
        auto right=validWings(t);
        for(auto& a:left)for(auto& b:right)cat.stars.push_back({a[0],a[1],a[2],a[3],b[0],b[1],b[2],b[3]});
    }
    return cat;
}
bool join(const Catalogue& a,const Catalogue& b,const Family& fixed,Family& out){
    if(a.stars.empty()||b.stars.empty())return false;
    using Bits=array<uint64_t,4>;
    vector<Bits> blocked(b.rows.size());
    for(unsigned i=0;i<b.rows.size();i++)for(unsigned j=0;j<a.rows.size();j++)
        if(!crossOk(a.rows[j],b.rows[i],fixed))blocked[i][j>>6]|=1ULL<<(j%64);
    size_t words=(b.stars.size()+63)/64;
    vector<vector<uint64_t>> accepted(a.rows.size(),vector<uint64_t>(words));
    vector<int> count(a.rows.size());
    for(unsigned i=0;i<b.stars.size();i++){
        Bits used{};for(auto j:b.stars[i])for(int w=0;w<4;w++)used[w]|=blocked[j][w];
        for(int w=0;w<4;w++){auto ok=~used[w];
            while(ok){int bit=countr_zero(ok);ok&=ok-1;auto j=unsigned(64*w+bit);if(j>=a.rows.size())break;
                accepted[j][i>>6]|=1ULL<<(i%64);count[j]++;}}
    }
    vector<vector<unsigned>> active(a.rows.size());
    for(unsigned j=0;j<a.rows.size();j++)for(unsigned w=0;w<words;w++)if(accepted[j][w])active[j].push_back(w);
    for(auto star:a.stars){
        sort(star.begin(),star.end(),[&](auto x,auto y){return count[x]<count[y];});
        for(auto w:active[star[0]]){
            auto yes=accepted[star[0]][w];
            for(int i=1;i<8&&yes;i++)yes&=accepted[star[i]][w];
            if(yes){
                auto k=64*w+countr_zero(yes);out=fixed;
                for(auto t:star)out.push_back(a.rows[t]);for(auto t:b.stars[k])out.push_back(b.rows[t]);
                return true;
            }
        }
    }
    return false;
}
int main(){
    ifstream fstar("star8.txt"),anchors("n27/three_anchors.txt");Family root;unsigned r;while(fstar>>r)root.push_back(r);
    if(root.size()!=8)return 1;
    unsigned p=(1<<15)|(1<<16),low=p|8190; // 1..12, 15, 16
    unsigned x,y,a,b,c,mult,k=0,covered=0,validRoots=0;
    uint64_t partial=0,pairs=0;
    while(anchors>>x>>y>>a>>b>>c>>mult){
        unsigned six=p|x|y;Family h=root;covered+=mult;++k;
        if(!extend(h,{six^a,six^b,six^c})){cout<<k<<" invalid-fixed "<<mult<<"\n";continue;}
        ++validRoots;
        auto A=makeStars(1<<13,low^x,h),B=makeStars(1<<14,low^y,h);Family found;
        partial+=A.stars.size()+B.stars.size();pairs+=uint64_t(A.stars.size())*B.stars.size();
        bool ok=A.stars.size()>B.stars.size()?join(A,B,h,found):join(B,A,h,found);
        cout<<k<<" "<<(ok?"found":"excluded")<<" "<<mult<<" "<<A.stars.size()<<" "<<B.stars.size()<<"\n";cout.flush();
        if(ok){cout<<"witness";for(auto t:found)cout<<" "<<t;cout<<"\n";return 2;}
    }
    cout<<"complete "<<k<<" labelled "<<covered<<" valid fixed "<<validRoots<<" conditional stars "<<partial<<" candidate pairs "<<pairs<<" witnesses 0\n";
}
