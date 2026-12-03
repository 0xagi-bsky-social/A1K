// For every possible exterior row and choice of incident second center, determine
// all feasible oriented complete-star row tags from the literal row census.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;using U=uint64_t;using Word=array<unsigned char,16>;using Pattern=array<unsigned char,2560>;
constexpr U guard=[](){U z=0;for(int j=0;j<8;j++)z|=64ull<<(7*j);return z;}();
struct Query{U lo;int hi;auto operator<=>(const Query&) const=default;};
int main(int argc,char**argv){
    assert(argc>=5);map<int,vector<U>> bank;ifstream raw(argv[1],ios::binary);assert(raw);Word z;
    while(raw.read(reinterpret_cast<char*>(z.data()),16)){
        int d[4]{};for(int m=0;m<16;m++)for(int j=0;j<4;j++)if(m&(1<<j))d[j]+=z[m];bool live=true;
        for(int x=0;x<4;x++){
            if(d[x]<6||d[x]>15)live=false;int h=2*z[0];for(int y=0;y<4;y++)if(y!=x)h+=z[1<<y];
            if(h>60||(d[x]<=7&&h>59))live=false;
            for(int y=0;y<x;y++){int co=0;for(int b=0;b<16;b++)if((b&(1<<x))&&(b&(1<<y)))co+=z[b];
                if(d[x]+d[y]<max(19,16+co))live=false;}
        }
        if(!live)continue;
        array<int,4> p{0,1,2,3};do{
            int j=p[0];if(d[j]<11)continue;
            int tag=0;for(int v=1;v<4;v++)tag=tag*8+z[(1<<j)|(1<<p[v])]+4*z[15^(1<<p[v])];
            U ext=0;for(int m=0;m<8;m++){int s=0;for(int k=0;k<3;k++)s|=((m>>k)&1)<<p[k+1];ext|=U(z[s])<<(7*m);}
            bank[512*(d[j]-11)+tag].push_back(ext);
        }while(next_permutation(p.begin(),p.end()));
    }
    int records=0;for(auto&[k,v]:bank){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());records+=v.size();sort(v.begin(),v.end(),[](U a,U b){return make_pair(a&63,a)>make_pair(b&63,b);});}
    cout<<"secondary mark classes "<<bank.size()<<" distinct words "<<records<<endl;
    string dir=argv[2];for(int x=3;x<argc;x++){
        int id=stoi(argv[x]);ifstream g(dir+"/group_"+to_string(id)+".txt"),b(dir+"/mate_bound_"+to_string(id)+".txt");assert(g&&b);
        vector<int>K(16);for(int&r:K)g>>r;
        map<Query,int> cache;vector<Pattern> book;vector<int> entries;ofstream out(dir+"/secondary_caps_"+to_string(id)+".bin",ios::binary);int s,k0,u,n=0;long long possible=0;
        while(b>>s>>k0>>u){
            for(int z=s;z;z&=z-1){int q=z&-z;array<int,3> vs;int n0=0;for(int w=s^q;w;w&=w-1)vs[n0++]=w&-w;
                array<int,8>min{};for(int t:K)if(!(t&q)){int m=0;for(int j=0;j<3;j++)if(t&vs[j])m|=1<<j;min[m]++;}
                assert(min[0]==k0);U req=0;for(int j=0;j<8;j++)req|=U(min[j])<<(7*j);
                // The already established twelve-missed bound gives 18. At
                // eleven the separate completed twenty-neighbor result gives 19.
                int cap=k0>=11?std::min(u,19):u;
                Query key{req,cap};auto it=cache.find(key);
                if(it==cache.end()){
                    Pattern p{};for(auto const&[tag,options]:bank)for(U w:options){
                        if(int(w&63)<=cap&&(((w|guard)-req)&guard)==guard){p[tag]=1+(w&63);break;}
                    }it=cache.emplace(key,book.size()).first;book.push_back(p);
                }
                entries.insert(entries.end(),{s,q,it->second});n++;
                for(auto f:book[it->second])possible+=f>0;
            }
        }
        int num=book.size();out.write((char*)&num,4);for(auto& p:book)out.write((char*)p.data(),p.size());out.write((char*)entries.data(),4*entries.size());
        assert(n==9520);cout<<id<<" exterior/center positions "<<n<<" distinct reduced fibers "<<cache.size()<<" permitted row tags "<<possible<<endl;
    }
}
