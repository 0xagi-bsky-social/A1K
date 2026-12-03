// Exact trace matrix for a size-thirteen closed neighborhood on sixteen actual sites.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <vector>
#include <stdexcept>
using namespace std;
static vector<int8_t> mat;
static vector<int32_t> caps,rhs,trace;
static constexpr int combs[5]={20,16,6,2,1};
static int cnt(int x){return popcount(unsigned(x));}
static int choose(int n,int k){if(k<0||k>n)return 0;int z=1;for(int i=1;i<=k;++i)z=z*(n-i+1)/i;return z;}

static int construct(const int* f,int nf,const int* ds,bool tight,int board=16,int maxDegree=16,bool shore=false,const int* roster=nullptr,int disLimit=0){
    mat.clear();caps.clear();rhs.clear();trace.clear();
    int used=0,special=-1;for(int i=0;i<nf;++i)used|=f[i];int s=bit_width(unsigned(used)),tail=board-s;
    if(s>board||s<4||f[0]!=15||board<16||board>18)return -1;
    if(!disLimit)disLimit=tight?19:20;
    const int gain=20-disLimit;
    const int minDegree=disLimit==18?8:tight?(board==17&&maxDegree==14?9:7):6;
    for(int i=0;i<4;++i)if(ds[i]==16)special=i;
    vector<pair<int,int>> pairs;
    for(int a=0;a<nf;++a)for(int b=0;b<a;++b)pairs.emplace_back(f[a]|f[b],f[a]&f[b]);
    for(int t=0;t<1<<s;++t){
        int k=cnt(t);if(k>4||4-k>tail||cnt(t&15)>1)continue;
        bool okay=find(f,f+nf,t)==f+nf;for(auto [u,m]:pairs)if((t&u)==m){okay=false;break;}
        if(okay){trace.push_back(t);caps.push_back(min(choose(tail,4-k),combs[k]));}
    }
    auto add=[&](auto fn,int bound){
        size_t prev=mat.size();bool any=false;
        for(int t:trace){int w=fn(t);mat.push_back(w);any|=w!=0;}
        if(any||bound<0)rhs.push_back(bound);else mat.resize(prev);
    };
    auto total=[&](auto fn,int high){
        for(int a=0;a<nf;++a)high-=fn(f[a]);
        add(fn,high);
    };
    auto low=[&](auto fn,int floor){total([&](int t){return -int(fn(t));},-floor);};
    add([](int){return 1;},57-nf);add([](int){return -1;},nf-57);
    for(int i=0;i<s;++i){
        auto has=[i](int t){return (t>>i)&1;};
        total(has,i<4?ds[i]:min(maxDegree,special>=0?15:16));low(has,i<4?ds[i]:minDegree);
    }
    if(tail){
        total([&](int t){return 4-cnt(t);},min(maxDegree*tail,15*tail+(special<0)));
        low([&](int t){return 4-cnt(t);},minDegree*tail);
    }
    int dsum=ds[0]+ds[1]+ds[2]+ds[3];
    for(int mask=1;mask<(1<<s);++mask){
        int k=cnt(mask);if(k==2||k==3){
            total([&](int t){return (t&mask)==mask;},k==2?6:2);
            bool shared=false;for(int i=0;i<nf;++i)if((f[i]&mask)==mask){shared=true;break;}
            if(shared)low([&](int t){return bool(t&mask);},(k==2?18:29)+gain);
        }
        if(!(mask&15) && k<=3){
            int other=board-4-k;
            int lower=228-dsum-min(maxDegree*other,15*other+(special<0));
            if(lower>6*k)low([&](int t){return cnt(mask&t);},lower);
        }
    }
    constexpr int fib[4]={20,8,3,1};
    for(int a=0;a<nf;++a){
        int r=f[a];
        for(int q=(r-1)&r;;q=(q-1)&r){
            total([&](int t){return (t&r)==q;},q?fib[cnt(q)]:disLimit);
            if(q==0)break;
        }
        low([&](int t){return !(t&r);},13);
        total([&](int t){return cnt(t&r)>=2;},13);
        for(int i=0;i<s;++i)if((r>>i)&1){
            int bit=1<<i;
            auto weight=[&](int t){return int(bool(t&bit))+int((t&r)==bit);};
            total(weight,min(maxDegree+8,special<0||special==i?24:23));
            int others=min(3*(maxDegree+8),69+(special<0||(special!=i&&bool(r&(1<<special)))));
            total([&](int t){return int(cnt(t&r)==3)-weight(t);},others-(76+2*gain));
        }
    }
    if(shore){
        // Each disjoint neighborhood is intersecting. For a twenty-neighbor row,
        // its shore uses at least twelve sites and has maximum point degree ten.
        // A degree-fifteen or sixteen point has multiplicity at most eight in the shore.
        for(int a=0;a<nf;++a){
            int r=f[a];
            for(int i=0;i<s;++i)if(!(r&(1<<i))){
                int cap=i<4 && ds[i]>=15?8:10;
                int slack=(i<4?ds[i]:maxDegree)-cap;
                if(slack<=0)continue;
                total([&](int x){return (x&r)?0:slack+((x>>i)&1);},20*slack+cap);
            }
            for(int excluded=0;excluded<(1<<s);++excluded){
                if((excluded&r)!=r)continue;
                int remaining=board-cnt(excluded);
                if(remaining<9||remaining>11)continue;
                total([&](int x){return !(x&excluded);},remaining+8);
            }
        }
        // A marked substar and all rows through q meeting that substar are
        // pairwise intersecting after omitting the other rows through p.
        // The independence number of a hypothetical 57-family is at most 20.
        if(nf<63){
            vector<uint64_t> misses(1<<s);
            auto fill=[&](int x){
                uint64_t z=0;for(int a=0;a<nf;++a)if(!(x&f[a]))z|=uint64_t(1)<<a;
                misses[x]=z;
            };
            for(int x:trace)fill(x);
            for(int a=0;a<nf;a++)fill(f[a]);
            for(int p=0;p<s;p++){
                uint64_t whole=0;
                for(int a=0;a<nf;a++)if(f[a]&(1<<p))whole|=uint64_t(1)<<a;
                int d=popcount(whole);if(d<8)continue;
                vector<uint64_t> tests{whole};
                if(d>=11)for(uint64_t b=whole;b;b&=b-1)tests.push_back(whole^(b&-b));
                for(auto subset:tests)for(int q=0;q<s;q++)if(q!=p)
                    total([&](int x){return !(x&(1<<p)) && (x&(1<<q)) && !(misses[x]&subset);},20-popcount(subset));
            }
        }
    }
    if(roster){
        // Fixed degrees for the four root sites have already been removed from the sorted roster.
        const int remaining=board-4;
        vector<int> bottom(remaining+1),top(remaining+1);
        for(int k=1;k<=remaining;k++){bottom[k]=bottom[k-1]+roster[k-1];top[k]=top[k-1]+roster[remaining-k];}
        for(int mask=16;mask<(1<<s);mask+=16){
            int k=cnt(mask);if(k>3)continue;
            auto weight=[&](int x){return cnt(mask&x);};
            if(k==1||bottom[k]>k*bottom[1])low(weight,bottom[k]);
            if(k==1||top[k]<k*top[1])total(weight,top[k]);
        }
        if(tail){
            low([&](int x){return 4-cnt(x);},bottom[tail]);
            total([&](int x){return 4-cnt(x);},top[tail]);
        }
    }
    return int(trace.size());
}
extern "C" int generateN(const int* f,int nf,const int* ds){return construct(f,nf,ds,false);}
extern "C" int generateTight(const int* f,int nf,const int* ds){return construct(f,nf,ds,true);}
extern "C" int generateBoard(const int* f,int nf,const int* ds,int board,int maxDegree){return construct(f,nf,ds,false,board,maxDegree);}
extern "C" int generateShore(const int* f,int nf,const int* ds,int board,int maxDegree){return construct(f,nf,ds,false,board,maxDegree,true);}
extern "C" int generateNo20Board(const int* f,int nf,const int* ds,int board,int maxDegree,const int* rest,int shore){return construct(f,nf,ds,true,board,maxDegree,shore,rest);}
extern "C" int generateDis18(const int* f,int nf,const int* ds,int board,int maxDegree,const int* rest,int shore){return construct(f,nf,ds,true,board,maxDegree,shore,rest,18);}
extern "C" int generateProfile(const int* f,int nf,const int* ds,int board,int maxDegree,const int* rest,int shore){return construct(f,nf,ds,false,board,maxDegree,shore,rest);}
extern "C" int generate(const int* f,const int* ds){return generateN(f,13,ds);}
extern "C" int nrows(){return int(rhs.size());}
extern "C" const int8_t* coefficients(){return mat.data();}
extern "C" const int32_t* bounds(){return rhs.data();}
extern "C" const int32_t* ceilings(){return caps.data();}
extern "C" const int32_t* trace_masks(){return trace.data();}
