#pragma once
// Saturate marked ground sites in the cap-two family, holding the first eight-star fixed.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using Mask=unsigned;
using Rows=std::vector<Mask>;
using namespace std;
int v,target;
Rows root;
vector<array<int,3>> tetra(const array<int,6>& p){
    return {{p[0],p[1],p[2]},{p[0],p[3],p[4]},{p[1],p[3],p[5]},{p[2],p[4],p[5]}};
}
vector<int> pts(Mask s){vector<int>r;while(s){r.push_back(countr_zero(s));s&=s-1;}return r;}
bool valid(const Rows& fixed,Mask r){
    for(unsigned i=0;i<fixed.size();i++){
        Mask common=r&fixed[i]; if(popcount(common)>2)return false;
        for(unsigned j=0;j<i;j++)if((fixed[j]&r)==common&&(fixed[j]&fixed[i])==common)return false;
    }
    return true;
}
int pcenter;
vector<Rows> linkAt(int c){
    Mask q=1u<<c,full=(1u<<v)-1;Rows anchors;
    for(Mask s:root)if(s&q)anchors.push_back(s);
    if(anchors.size()!=2)abort();
    Mask common=anchors[0]&anchors[1],core=anchors[0]|anchors[1];
    if(common!=(q|(1u<<pcenter)))abort();
    auto aa=pts(anchors[0]^common),bb=pts(anchors[1]^common);
    vector<Rows> out;
    do{
        for(int z:pts(full^core)){
            Mask tip=1u<<z;
            Mask x=q|tip|(1u<<aa[0])|(1u<<bb[0]);
            Mask y=q|tip|(1u<<aa[1])|(1u<<bb[1]);
            Rows now=root;
            if(!valid(now,x))continue;now.push_back(x);
            if(!valid(now,y))continue;now.push_back(y);
            Mask allow=full^(core|tip);
            for(Mask s=allow;s;s=(s-1)&allow){
                if(popcount(s)!=6)continue;
                array<int,6> ids;auto e=pts(s);copy(e.begin(),e.end(),ids.begin());
                do{
                    auto tri=tetra(ids);
                    // Choose exactly one of 24 vertex relabelings of a tetrahedron.
                    Rows four;for(auto a:tri)four.push_back(q|(1u<<a[0])|(1u<<a[1])|(1u<<a[2]));
                    if(!is_sorted(four.begin(),four.end()))continue;
                    Rows cur=now;
                    for(Mask r:four){if(!valid(cur,r))break;cur.push_back(r);}
                    if(cur.size()==root.size()+6){
                        Rows star=anchors;star.push_back(x);star.push_back(y);star.insert(star.end(),four.begin(),four.end());
                        sort(star.begin(),star.end());out.push_back(star);
                    }
                }while(next_permutation(ids.begin(),ids.end()));
            }
        }
    }while(next_permutation(bb.begin(),bb.end()));
    return out;
}
