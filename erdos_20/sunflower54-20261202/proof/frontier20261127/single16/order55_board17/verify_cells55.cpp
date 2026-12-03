// Direct equalities between literal traces on every permuted four-set and both exported tables.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <unordered_set>
using namespace std;
using U=uint64_t;
template<int M> U readWord(const array<int,M>& v,int bits){
    U word=0;for(int x:v){assert(x>=0&&x<(1<<bits));word=(word<<bits)|x;}return word;
}
int main(int argc,char**argv){
    assert(argc==4);
    ifstream cells(argv[1],ios::binary),anch(argv[2]),neigh(argv[3]);assert(cells&&anch&&neigh);
    unordered_set<U> roots,angles,rootInput,angleInput;
    array<int,3> order{},degs{};array<int,8> exterior{};int d;
    while(anch>>order[0]>>order[1]>>order[2]){
        for(int& v:exterior)anch>>v;
        assert(rootInput.insert((readWord<3>(order,3)<<48)|readWord<8>(exterior,6)).second);
    }
    while(neigh>>d>>order[0]>>order[1]>>order[2]>>degs[0]>>degs[1]>>degs[2]){
        assert(angleInput.insert((U(d)<<24)|(readWord<3>(order,3)<<15)|readWord<3>(degs,5)).second);
    }
    array<unsigned char,16> c{};int raw=0,accepted=0;
    while(cells.read(reinterpret_cast<char*>(c.data()),16)){
        ++raw;int total=0;array<int,4> deg{};
        for(int m=0;m<16;m++){total+=c[m];for(int j=0;j<4;j++)if(m&(1<<j))deg[j]+=c[m];}assert(total==55&&c[15]==1);
        bool legal=true;
        for(int j=0;j<4;j++){
            int h=2*c[0];for(int k=0;k<4;k++)if(k!=j){h+=c[1<<k];if(deg[j]+deg[k]<18)legal=false;}
            if(h>60||(deg[j]<=7&&h>59))legal=false;
        }
        if(!legal)continue;
        ++accepted;array<int,4> pi{0,1,2,3};
        do{
            array<int,16> v{};for(int m=0;m<16;m++){int physical=0;for(int j=0;j<4;j++)if(m&(1<<j))physical|=1<<pi[j];v[m]=c[physical];}
            for(int j=0;j<3;j++){
                const int z=2<<j;order[j]=v[1|z]+4*v[15^z];degs[j]=deg[pi[j+1]];
            }
            d=deg[pi[0]];
            angles.insert((U(d)<<24)|(readWord<3>(order,3)<<15)|readWord<3>(degs,5));
            if(d==16){
                for(int j=0;j<8;j++)exterior[j]=v[j<<1];
                roots.insert((readWord<3>(order,3)<<48)|readWord<8>(exterior,6));
            }
        }while(next_permutation(pi.begin(),pi.end()));
    }
    assert(cells.eof()&&anch.eof()&&neigh.eof());
    assert(roots==rootInput&&angles==angleInput);
    cout<<raw<<" literal trace tables, "<<accepted<<" satisfy both local thresholds, "<<24ll*accepted<<" point orders checked\n";
    cout<<roots.size()<<" eight-cell rooted records and "<<angles.size()<<" marked degree patterns exactly equal\n";
}
