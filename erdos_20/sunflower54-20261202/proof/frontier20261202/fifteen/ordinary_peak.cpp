// Check tagged degree consistency at an eight-site, with exact degree sum and optional prohibition of incident maxima.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using T=array<int,3>;
struct Face{T sites;int type;};
int code(T a){return 64*a[0]+8*a[1]+a[2];}
int main(int argc,char**argv){assert(argc==5);
    ifstream cells(argv[1],ios::binary),cat(argv[2]);ofstream audit(argv[3]);int board=stoi(argv[4]);assert(cells&&cat&&audit);
    array<set<T>,512> goods;array<uint8_t,16> c;
    while(cells.read(reinterpret_cast<char*>(c.data()),16)){
        array<int,4>d{};for(int m=0;m<16;m++)for(int j=0;j<4;j++)if(m>>j&1)d[j]+=c[m];
        if(*min_element(d.begin(),d.end())<8||count(d.begin(),d.end(),15)!=1)continue;
        bool ok=true;for(int j=0;j<4;j++){int h=2*c[0];for(int k=0;k<4;k++)if(k!=j)h+=c[1<<k];if(h>60)ok=false;
            for(int i=0;i<j;i++){int mask=(1<<i)|(1<<j),both=0;for(int m=0;m<16;m++)if((m&mask)==mask)both+=c[m];
                if(d[i]+d[j]<max(19,16+both))ok=false;}}
        if(!ok)continue;array<int,4> perm{0,1,2,3};do{
            int x=perm[3];if(d[x]!=15)continue;T t{},a{};for(int j=0;j<3;j++){
                int y=perm[j];t[j]=c[(1<<x)|(1<<y)]+4*c[15^(1<<y)];a[j]=d[y];}goods[code(t)].insert(a);
        }while(next_permutation(perm.begin(),perm.end()));
    }
    int total=0,spanOk=0,rowOk=0,any=0,non=0,quota=0;
    for(string l;getline(cat,l);){istringstream s(l);int d;s>>d;if(d!=15)continue;int idx=total++,used=0;vector<int>K(d);
        for(int& r:K){s>>r;used|=r;}if(int(bit_width(unsigned(used)))>=board)continue;spanOk++;
        vector<Face> faces;
        for(int e:K){T tag,labs;int j=0;for(int m=e;m;m&=m-1){int b=m&-m,v=0;for(int r:K)if(r!=e)v+=int((r&e)==b)+4*int((r&e)==(e^b));
            tag[j]=v;labs[j++]=countr_zero(unsigned(b));}faces.push_back({labs,code(tag)});}
        if(any_of(faces.begin(),faces.end(),[&](auto f){return goods[f.type].empty();}))continue;rowOk++;
        auto test=[&](bool avoid){
            long long nodes=0;auto go=[&](auto&& self,array<int,17> grades,int unseen)->int{
                if(++nodes>10000)return 2;
                int lo=15,hi=15;for(int j=0;j<board-1;j++){lo+=grades[j]?grades[j]:8;hi+=grades[j]?grades[j]:15;}
                if(lo>220||hi<220)return 0;if(!unseen)return 1;
                int pick=-1;vector<T> best;for(int m=unseen;m;m&=m-1){int j=countr_zero(unsigned(m));auto f=faces[j];vector<T> opts;
                    for(auto q:goods[f.type]){if(avoid&&count(q.begin(),q.end(),15)>=2)continue;
                        bool ok=true;for(int t=0;t<3;t++)if(grades[f.sites[t]]&&grades[f.sites[t]]!=q[t])ok=false;if(ok)opts.push_back(q);}
                    if(opts.empty())return 0;if(pick<0||opts.size()<best.size()){pick=j;best=move(opts);}}
                for(auto t:best){auto n=grades;for(int j=0;j<3;j++)n[faces[pick].sites[j]]=t[j];
                    int r=self(self,n,unseen^(1<<pick));if(r)return r;}return 0;
            };return go(go,{},32767);};
        int uncon=test(false);if(!uncon)continue;any++;int avoid=uncon;non+=bool(avoid);quota+=(uncon==2||avoid==2);
        audit<<idx<<" "<<uncon<<" "<<avoid<<"\n";
    }
    cout<<"sites "<<board<<" physical eights "<<total<<" span "<<spanOk<<" legal rows "<<rowOk<<" unrestricted degree projection "<<any<<" still possible without coincident fifteens "<<non<<" quota incl conservative "<<quota<<endl;
}
