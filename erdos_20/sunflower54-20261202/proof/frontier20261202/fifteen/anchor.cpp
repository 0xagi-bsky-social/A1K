#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
using namespace std;
int main(int argc,char**argv){
    assert(argc==3);ifstream f(argv[1],ios::binary);ofstream out(argv[2]);assert(f&&out);
    array<uint8_t,16> c;set<array<int,11>> all;int total=0,used=0;
    while(f.read(reinterpret_cast<char*>(c.data()),16)){
        ++total;array<int,4>d{};bool good=true;
        for(int x=0;x<4;x++)for(int m=0;m<16;m++)if(m>>x&1)d[x]+=c[m];
        for(int x=0;x<4;x++){
            int h=2*c[0];for(int y=0;y<4;y++)if(y!=x)h+=c[1<<y];
            if(h>(d[x]<=7?59:60))good=false;
            for(int y=x+1;y<4;y++){
                int both=(1<<x)|(1<<y),co=0;
                for(int m=0;m<16;m++)if((m&both)==both)co+=c[m];
                assert(co>=1&&co<=6);
                if(d[x]+d[y]<max(19,16+co))good=false;
            }
        }
        if(!good)continue;
        array<int,4> order{0,1,2,3};
        do{
            int x=order[3];if(d[x]!=15)continue;
            array<int,11> key{};for(int j=0;j<3;j++){
                int y=order[j];key[j]=c[(1<<x)|(1<<y)]+4*c[15^(1<<y)];
            }
            for(int m=0;m<8;m++){
                int orig=0;for(int j=0;j<3;j++)if(m>>j&1)orig|=1<<order[j];
                key[3+m]=c[orig];
            }
            all.insert(key);++used;
        }while(next_permutation(order.begin(),order.end()));
    }
    for(auto const& a:all){for(int v:a)out<<v<<' ';out<<'\n';}
    cout<<"all raw cells "<<total<<" good fifteen-corner permutations "<<used<<" distinct ordered exterior words "<<all.size()<<endl;
}
