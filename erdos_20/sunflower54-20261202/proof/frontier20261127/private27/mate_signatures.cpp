// Project a complete exterior point link onto three distinguished core labels, including absent labels.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using LL=long long;
struct Price {LL loss=1LL<<60;int w=0,marked=0,shoreMin=1000000,shoreMax=0,crossMax=0;};
using Hist=array<int,7>;
#include "../support/twin_flags.hpp"
uint64_t key(const Hist& h){uint64_t x=0;for(int j=0;j<7;j++)x|=uint64_t(h[j])<<(5*j);return x;}
Hist decode(uint64_t x){Hist h;for(int j=0;j<7;j++)h[j]=(x>>(5*j))&31;return h;}
void update(Price& a,LL l,int w,int m,int lo=0,int hi=0,int cm=0){a.shoreMin=min(a.shoreMin,lo);a.shoreMax=max(a.shoreMax,hi);a.crossMax=max(a.crossMax,cm);a.loss=min(a.loss,l);a.w=max(a.w,w);a.marked=max(a.marked,m);}
int main(int argc,char**argv){
    if(argc!=3&&argc!=4)return 2;ifstream in(argv[1]);ofstream out(argv[2]);if(!in||!out)return 3;
    const bool flagged=argc==4;set<int> allowedFlags;map<array<uint64_t,4>,Price> markedData,markedAll;
    if(flagged){ifstream flags(argv[3]);int f;while(flags>>f)allowedFlags.insert(f);if(!allowedFlags.count(0))return 4;}
    unordered_map<uint64_t,Price> data,all;int d,n,w,ct=0;LL loss,tried=0,allowed=0;
    while(in>>d>>n>>w>>loss){
        vector<unsigned> row(d),site(n+1);vector<int>B(d);
        for(auto&r:row)in>>r;for(auto&v:B)in>>v;
        vector<array<unsigned,3>> pairs(d);
        for(int i=0;i<d;i++){
            for(int j=0;j<n;j++)if(row[i]&(1u<<j))site[j]|=1u<<i;
            for(int j=0;j<i;j++){int k=popcount(row[i]&row[j]);assert(k<3);pairs[i][k]|=1u<<j;}
        }
        unsigned full=(1u<<d)-1;ct++;
        vector<PairInfo> info;if(flagged){for(int i=0;i<n;i++)info.push_back(pair_info(row,i));info.emplace_back();}
        for(int a=0;a<=n;a++)for(int b=min(a+1,n);b<=n;b++)for(int c=min(b+1,n);c<=n;c++){
            tried++;
            unsigned A=site[a],K=site[b],C=site[c];
            if(!(A&K&C))continue;
            array<unsigned,7> q{full&~(A|K|C),A&~(K|C),K&~(A|C),A&K&~C,C&~(A|K),A&C&~K,K&C&~A};
            bool good=false;Hist hist;int outside=0;
            for(int j=0;j<7;j++){
                hist[j]=popcount(q[j]);
                if(good||hist[j]<2)continue;
                for(unsigned f=q[j];f;f&=f-1)if(pairs[countr_zero(f)][popcount(unsigned(j))]&q[j]){good=true;break;}
            }
            allowed++;
            array<uint64_t,4> signature{key(hist),0,0,0};
            if(flagged){
                signature[1]=info[a].flag(b,c);signature[2]=info[b].flag(a,c);signature[3]=info[c].flag(a,b);
                bool possible=true;for(int j=1;j<=3;j++)possible&=allowedFlags.count(signature[j])||allowedFlags.count(swap_flag(signature[j]));
                if(!possible)continue;
            }
            for(unsigned f=q[0];f;f&=f-1)outside+=B[countr_zero(f)];
            if(flagged){
                int shore=0,cross=0;
                const int value[3]={6,3,2};
                for(int i=0;i<d;i++)for(int k=0;k<3;k++){
                    if(q[0]&(1u<<i)){
                        shore+=value[k]*popcount(pairs[i][k]&q[0]);
                        cross+=value[k]*popcount(pairs[i][k]&(full^q[0]));
                    }else cross+=value[k]*popcount(pairs[i][k]&q[0]);
                }
                update(markedData[signature],loss,w,w-outside,shore,shore,cross);
            }
            else update(data[key(hist)],loss,w,w-outside);
        }
    }
    if(flagged){
        for(auto& [code,price]:markedData){
            auto h=decode(code[0]);array<int,3> perm{0,1,2};
            do{
                Hist v{};array<uint64_t,4> z{};
                for(int j=0;j<7;j++){int m=0;for(int t=0;t<3;t++)if(j&(1<<t))m|=1<<perm[t];v[m]=h[j];}
                z[0]=key(v);bool possible=true;
                for(int j=0;j<3;j++){
                    int first=j==0?1:0,second=j==2?1:2;
                    int f=perm[first]<perm[second]?code[1+j]:swap_flag(code[1+j]);
                    z[1+perm[j]]=f;possible&=allowedFlags.count(f);
                }
                if(possible)update(markedAll[z],price.loss,price.w,price.marked,price.shoreMin,price.shoreMax,price.crossMax);
            }while(next_permutation(perm.begin(),perm.end()));
        }
        for(auto&[z,v]:markedAll){
            for(int a:decode(z[0]))out<<a<<" ";out<<v.loss<<" "<<v.w<<" "<<v.marked;
            for(int j=1;j<=3;j++)out<<" "<<z[j];out<<" "<<v.shoreMin<<" "<<v.shoreMax<<" "<<v.crossMax<<"\n";
        }
        cout<<"physical "<<ct<<" distinct pair-role projections "<<markedAll.size()<<" compatible flags "<<allowedFlags.size()<<endl;
        return 0;
    }
    for(auto& [code,price]:data){
        auto h=decode(code);array<int,3> perm{0,1,2};
        do{
            Hist v{};
            for(int j=0;j<7;j++){int m=0;for(int t=0;t<3;t++)if(j&(1<<t))m|=1<<perm[t];v[m]=h[j];}
            update(all[key(v)],price.loss,price.w,price.marked);
        }while(next_permutation(perm.begin(),perm.end()));
    }
    vector<uint64_t> ordered;for(auto&[key,val]:all)ordered.push_back(key);sort(ordered.begin(),ordered.end());
    for(auto k:ordered){auto&val=all[k];for(int v:decode(k))out<<v<<" ";out<<val.loss<<" "<<val.w<<" "<<val.marked<<"\n";}
    cout<<"physical "<<ct<<" mark triples "<<tried<<" with sibling-replacement blocker "<<allowed<<" complete exterior signatures "<<all.size()<<endl;
}
