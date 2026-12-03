// Independent per-cell upper and lower contributions of a complete exterior star.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <vector>
using namespace std;
#include "../support/twin_flags.hpp"
using Key = array<int, 10>;
struct Bounds {
    array<int,7> pairs_lo, pairs_hi{}, corner_lo, corner_hi{}, cross_hi{};
    Bounds() { pairs_lo.fill(100000); corner_lo.fill(100000); }
    void add(int i,int pairs,int corner,int cross) {
        pairs_lo[i]=min(pairs_lo[i],pairs);
        pairs_hi[i]=max(pairs_hi[i],pairs);
        corner_lo[i]=min(corner_lo[i],corner);
        corner_hi[i]=max(corner_hi[i],corner);
        cross_hi[i]=max(cross_hi[i],cross);
    }
};
int main(int argc,char** argv) {
    if(argc!=4) return 2;
    ifstream src(argv[1]), requested(argv[2]);
    ofstream out(argv[3]);
    if(!src||!requested||!out) return 3;
    map<Key, Bounds> bank; int old[16];
    while(requested>>old[0]) {
        for(int j=1;j<16;++j) requested>>old[j];
        Key key{}; copy_n(old,7,key.begin()); copy_n(old+10,3,key.begin()+7);
        assert(bank.emplace(key,Bounds()).second);
    }
    int d,n,w; long long loss;
    while(src>>d>>n>>w>>loss) {
        vector<unsigned> tri(d),site(n+1); vector<int> corner(d);
        for(auto& t:tri) src>>t;
        for(auto& t:corner) src>>t;
        vector<PairInfo> flag; vector<array<unsigned,3>> overlaps(d);
        for(int i=0;i<n;i++) flag.push_back(pair_info(tri,i));
        flag.emplace_back();
        for(int i=0;i<d;i++) {
            for(int k=0;k<n;k++) if(tri[i]>>k&1)site[k]|=1u<<i;
            for(int j=0;j<d;j++) if(i!=j)overlaps[i][popcount(tri[i]&tri[j])]|=1u<<j;
        }
        unsigned full=(1u<<d)-1;
        for(int a=0;a<=n;a++) for(int b=min(a+1,n);b<=n;b++) for(int c=min(b+1,n);c<=n;c++) {
            array<unsigned,3> marks{site[a],site[b],site[c]};
            if(marks[0]&marks[1]&marks[2])continue;
            array<unsigned,7> mask{};
            for(int j=0;j<7;j++){mask[j]=full;for(int t=0;t<3;t++)mask[j]&=(j>>t&1)?marks[t]:~marks[t];}
            int f[3]={flag[a].flag(b,c),flag[b].flag(a,c),flag[c].flag(a,b)};
            array<int,3> perm{0,1,2};
            array<int,7> h{},s{},cornerSum{},cross{};
            bool computed=false;
            for(int j=0;j<7;j++)h[j]=popcount(mask[j]);
            do {
                int remap[7]; Key key{};
                for(int j=0;j<7;j++){
                    remap[j]=0;for(int k=0;k<3;k++)if(j>>k&1)remap[j]|=1<<perm[k];
                    key[remap[j]]=h[j];
                }
                for(int j=0;j<3;j++){
                    int u=j==0?1:0,v=j==2?1:2;
                    key[7+perm[j]]=perm[u]<perm[v]?f[j]:swap_flag(f[j]);
                }
                auto found=bank.find(key);if(found==bank.end())continue;
                if(!computed){
                    for (int j=0;j<7;j++){
                        int t=popcount(unsigned(j));
                        for(unsigned R=mask[j];R;R&=R-1){
                            int i=countr_zero(R);cornerSum[j]+=corner[i];
                            for(int z=t;z<=2;z++)
                                s[j]+=(6/(1+z-t))*popcount(overlaps[i][z]&mask[j]&((1u<<i)-1));
                            for(int k=0;k<7;k++)if(!(k&j)&&k!=j)
                                for(int z=0;z<=2;z++)cross[j]+=(6/(1+z))*popcount(overlaps[i][z]&mask[k]);
                        }
                    }
                    computed=true;
                }
                // Accepting all presentations with this key, even without a private-move
                // blocker, enlarges the domain. It is safe for either direction of bound.
                for(int j=0;j<7;j++)found->second.add(remap[j],s[j],cornerSum[j],cross[j]);
            } while(next_permutation(perm.begin(),perm.end()));
        }
    }
    for(auto& [key,v]:bank) {
        for(auto x:key)out<<x<<" ";
        for(auto a:{v.pairs_lo,v.pairs_hi,v.corner_lo,v.corner_hi,v.cross_hi})
            for(auto x:a){assert(x>=0&&x<100000);out<<x<<" ";}
        out<<"\n";
    }
    cout<<"supplementary cell signatures "<<bank.size()<<"\n";
}
