#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
int main(int argc,char**argv){
    assert(argc==4);ifstream f(argv[1],ios::binary),links(argv[2]);ofstream out(argv[3]);assert(f&&links&&out);
    array<array<int,8>,512> lower;for(auto& a:lower)a.fill(21);
    array<uint8_t,16> c;
    while(f.read(reinterpret_cast<char*>(c.data()),16)){
        array<int,4> d{};bool good=true;
        for(int i=0;i<4;++i)for(int m=0;m<16;++m)if(m>>i&1)d[i]+=c[m];
        for(int i=0;i<4;++i){
            int h=2*c[0];for(int j=0;j<4;++j)if(j!=i)h+=c[1<<j];
            if(h>(d[i]<=7?59:60))good=false;
            for(int j=0;j<i;++j){
                int mask=(1<<j)|(1<<i),co=0;for(int m=0;m<16;++m)if((m&mask)==mask)co+=c[m];
                if(d[i]+d[j]<max(19,16+co))good=false;
            }
        }
        if(!good)continue;
        array<int,4> perm{0,1,2,3};
        do{
            int x=perm[3];if(d[x]!=15)continue;
            int id=0;
            for(int j=0;j<3;j++){
                int y=perm[j],mark=c[(1<<x)|(1<<y)]+4*c[15^(1<<y)];assert(mark<8);id=8*id+mark;
            }
            for(int m=1;m<8;m++){
                int high=0;for(int j=0;j<3;j++)if(m>>j&1)high=max(high,d[perm[j]]);
                lower[id][m]=min(lower[id][m],high);
            }
        }while(next_permutation(perm.begin(),perm.end()));
    }
    string l;int id=0;
    while(getline(links,l)){
        istringstream s(l);int d;s>>d;if(d!=15)continue;vector<int>K;
        for(int x;s>>x;)K.push_back(x);assert(K.size()==15);
        int best=0,options=0;
        for(int row:K){
            int k=0;vector<int> sites;
            for(int mask=row;mask;mask&=mask-1){
                int b=mask&-mask,v=0;sites.push_back(b);
                for(int e:K)if(e!=row)v+=int((e&row)==b)+4*int((e&row)==(row^b));
                k=8*k+v;
            }
            for(int subset=1;subset<8;subset++){
                int n=lower[k][subset];if(n<12)continue;
                int support=0;for(int j=0;j<3;j++)if(subset>>j&1)support|=sites[j];
                assert(n<=15);out<<id<<' '<<n<<' '<<support<<'\n';best=max(best,n);++options;
            }
        }
        assert(best>=12);cout<<id<<' '<<best<<' '<<options<<'\n';++id;
    }
    assert(id==67);
}
