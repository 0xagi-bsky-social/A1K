// Independent trace census. Project onto the FIRST star and query equality there;
// then remove witnesses whose common intersection has a point outside this support.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using M=unsigned;
using W=uint64_t;
template<class T>vector<T> filedata(string name){
    ifstream f(name);assert(f);T x;vector<T> ret;while(f>>x)ret.push_back(x);return ret;
}
struct Side {
    int n;
    vector<W> patterns;
    unordered_map<W,vector<int>> cache;
    vector<M> triples;
    vector<W> tables;
    array<W,28> incident;
    int pbits;
    Side(string name,int p,int given=0):n(given?given:(name=="q"||name.starts_with("seven_")?7:6)),patterns(filedata<W>(given?name:"orient_"+name+".txt")),tables(1u<<p),pbits(p){}
    void init(const vector<int>& board,const vector<unsigned char>& equality,const vector<M>& subsets){
        triples.clear();incident.fill(0);
        M pivot=(1u<<pbits)-1;
        for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)for(int z=y+1;z<n;z++){
            M face=(1u<<board[x])|(1u<<board[y])|(1u<<board[z]);W j=W(1)<<triples.size();triples.push_back(face);
            for(int i:{x,y,z})incident[board[i]]|=j;
        }
        for(M t:subsets){
            W bits=0;
            for(int j=0;j<int(triples.size());j++)if(equality[(size_t(t)<<pbits)+(triples[j]&pivot)])bits|=W(1)<<j;
            tables[t]=bits;
        }
    }
    const vector<int>& options(M t,W outside){
        W incompatible=tables[t]&~outside;
        auto [pos,fresh]=cache.try_emplace(incompatible);
        if(fresh)for(int j=0;j<int(patterns.size());j++)if((patterns[j]&incompatible)==0)pos->second.push_back(j);
        return pos->second;
    }
    int charge(int j,M t)const{
        int count=0;
        for(W w=patterns[j];w;w&=w-1)count+=(triples[countr_zero(w)]&t)==t;
        return count;
    }
};
int main(int argc,char**argv){
    assert(argc==3 || argc==5 || argc==6);
    int expected=argc==6?stoi(argv[5]):18;
    int firstType=stoi(argv[1]),secondType=stoi(argv[2]);string leftname[]={"9","10","10","10"},rightname[]={"9","8a","8b","q"};
    vector<M> center=filedata<M>("first_"+to_string(firstType)+".txt");
    M pivot=0;for(M c:center)pivot|=c;
    int p=bit_width(pivot);assert((1u<<p)-1==pivot&&int(center.size())==expected);
    vector<M> subsets;vector<unsigned char> eq(size_t(1)<<(2*p));vector<int> centralUse(1u<<p);
    for(M t=0;t<=pivot;t++)if(popcount(t)<=4){
        subsets.push_back(t);for(auto c:center)centralUse[t]+=(c&t)==t;
        for(M b=0;b<=pivot;b++)if(popcount(b)<=3){
            for(M c:center)if((t&b)==(c&t)&&(t&b)==(b&c)){eq[(size_t(t)<<p)+b]=1;break;}
        }
    }
    Side left(argc>=5?argv[3]:leftname[secondType],p),right(argc>=5?argv[4]:rightname[secondType],p);
    ifstream fi("boards_"+to_string(firstType)+"_"+to_string(right.n)+".txt");assert(fi);
    int n,peak=0;long long boards=0,layouts=0,traces=0,kept=0;
    while(fi>>n){
        vector<int> x(left.n),y(right.n);for(auto& a:x)fi>>a;for(auto& b:y)fi>>b;
        left.init(x,eq,subsets);right.init(y,eq,subsets);
        int width=right.patterns.size();vector<int> sum(left.patterns.size()*width);
        auto visit=[&](M t,W hits_left,W hits_right,int k){
            ++traces;M inside=t&pivot;
            const auto& a=left.options(inside,hits_left);if(a.empty())return;
            const auto& b=right.options(inside,hits_right);if(b.empty())return;
            assert(t);++kept;
            int budget=k==1?20:k==2?6:k==3?2:1;
            if(k<4 && t==inside)budget-=centralUse[inside];
            vector<int> costs;for(int v:b)costs.push_back(k==4?0:right.charge(v,t));
            for(int u:a){
                int remain=budget-(k==4?0:left.charge(u,t));int* dst=sum.data()+u*width;
                for(int j=0;j<int(b.size());j++)dst[b[j]]+=max(0,remain-costs[j]);
            }
        };
        // Enumerate traces as all allowed disjoint pairs (inside, outside).
        for(M inside:subsets){
            const int size=popcount(inside);
            auto scan=[&](auto&& self,int next,M outside,W lx,W rx,int k)->void{
                visit(inside|outside,lx,rx,size+k);if(size+k==4)return;
                for(int i=next;i<n;i++)self(self,i+1,outside|(1u<<i),lx|left.incident[i],rx|right.incident[i],k+1);
            };
            scan(scan,p,0,0,0,0);
        }
        peak=max(peak,*max_element(sum.begin(),sum.end()));boards++;layouts+=sum.size();
    }
    cout<<firstType<<' '<<secondType<<' '<<boards<<' '<<layouts<<' '<<traces<<' '<<kept<<' '<<peak<<endl;
}
