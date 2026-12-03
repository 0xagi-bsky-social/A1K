// Complete conditional join for the single eight-center 17-site degree profile.
#define main parity_unused
#include "../parity_boards.cpp"
#undef main
#include <cstdint>
using Wing=array<unsigned short,4>;
struct RootInfo{Family pool;array<int,16> remaining{};};
constexpr unsigned FULL16=(1u<<16)-1,LOWORHIGH=FULL16^3u,P=1u<<16;
Family triples;vector<int> ids(1<<16,-1);vector<array<unsigned short,4>> allWings;vector<unsigned> spans;
bool appendable(const Family& rows,unsigned a){
    for(unsigned i=0;i<rows.size();i++){
        auto s=a&rows[i];if(popcount(s)>2)return false;
        for(unsigned j=0;j<i;j++)if((rows[j]&a)==s&&(rows[j]&rows[i])==s)return false;
    }
    return true;
}
bool compatible(unsigned a,unsigned b,const Family& h){
    auto s=a&b;if(popcount(s)>2)return false;
    for(unsigned r:h)if((r&a)==s&&(r&b)==s)return false;
    return true;
}
bool permitsSeven(const Family& h,int s){
    unsigned bit=1u<<s;Family link;
    for(auto r:h)if(r&bit)link.push_back(r^bit);
    for(auto x:link)for(auto y:link)if(y!=x&&(x&y))for(auto z:link)
        if(z!=x&&(x&z)&&!(y&z))return false;
    return true;
}
void init(){
    for(unsigned s=LOWORHIGH;s;s=(s-1)&LOWORHIGH)if(popcount(s)==3){ids[s]=triples.size();triples.push_back(s);}
    for(unsigned s=LOWORHIGH;s;s=(s-1)&LOWORHIGH)if(popcount(s)==6){
        for(auto& w:parityWing(s,0)){
            Wing a;for(int i=0;i<4;i++)a[i]=ids[w[i]];allWings.push_back(a);spans.push_back(s);
        }
    }
}
unsigned long long nodes=0,nodeLimit=2000000,starLimit=1000000;
bool paused=false;Family witness;
bool close(Family& h,const Family& pool,const array<int,16>& rem,int nleft){
    if(!nleft){witness=h;return true;}
    if(++nodes>nodeLimit){paused=true;return false;}
    array<int,16> ct{};unsigned viable=0;
    for(auto r:pool){
        bool ok=true;for(unsigned t=r;t;t&=t-1)if(rem[countr_zero(t)]<=0){ok=false;break;}
        if(!ok)continue;viable++;
        for(unsigned t=r;t;t&=t-1)ct[countr_zero(t)]++;
    }
    if(viable<(unsigned)nleft)return false;
    int pivot=-1;int slack=10000;
    for(int i=2;i<16;i++)if(rem[i]){
        if(rem[i]>nleft||ct[i]<rem[i])return false;
        if(ct[i]-rem[i]<slack){slack=ct[i]-rem[i];pivot=i;}
    }
    if(pivot<0)return false;
    // Branch on the first chosen row containing the required pivot, in the given order.
    unsigned bit=1u<<pivot;
    for(unsigned i=0;i<pool.size();i++){
        auto r=pool[i];if(!(r&bit))continue;
        auto nextRem=rem;bool ok=true;
        for(unsigned t=r;t;t&=t-1)if(--nextRem[countr_zero(t)]<0)ok=false;
        if(!ok)continue;
        Family next;for(unsigned j=0;j<pool.size();j++)if(j!=i&&(j>i||!(pool[j]&bit))){
            auto u=pool[j];bool good=true;for(unsigned t=u;t;t&=t-1)if(!nextRem[countr_zero(t)]){good=false;break;}
            if(good&&compatible(r,u,h))next.push_back(u);
        }
        h.push_back(r);if(close(h,next,nextRem,nleft-1))return true;h.pop_back();if(paused)return false;
    }
    return false;
}
struct Counts{unsigned marks=0,wings=0;unsigned long long stars=0;};
Counts test(const Family& base){
    array<int,16> deg{};array<bool,16> can{};
    for(int j=2;j<16;j++){for(auto t:base)deg[j]+=(t>>j)&1;can[j]=permitsSeven(base,j);}
    vector<unsigned> valid;vector<bool> isMark(1<<16,false);
    for(int a=2;a<16;a++)for(int b=2;b<a;b++)if(can[a]&&can[b]){
        unsigned mark=(1u<<a)|(1u<<b);
        bool ok=true;for(int j=2;j<16;j++)if(deg[j]>(j==a||j==b?7:4))ok=false;
        int both=0;for(auto r:base)both+=((r&mark)==mark);
        if(deg[a]+deg[b]-both<5)ok=false;
        if(ok){valid.push_back(mark);isMark[mark]=true;}
    }
    Counts count;count.marks=valid.size();if(valid.empty())return count;
    vector<bool> possible(triples.size());
    for(unsigned i=0;i<triples.size();i++)possible[i]=appendable(base,triples[i]|P);
    vector<vector<unsigned>> ww(1<<16);
    for(unsigned i=0;i<allWings.size();i++){
        auto& w=allWings[i];if(possible[w[0]]&&possible[w[1]]&&possible[w[2]]&&possible[w[3]]){
            ww[spans[i]].push_back(i);count.wings++;}
    }
    if(!count.wings)return count;
    // Compatibility with every base row, independent of which of the two external labels is high.
    Family boardOut;
    for(unsigned t=LOWORHIGH;t;t=(t-1)&LOWORHIGH)if(popcount(t)==4&&appendable(base,t))boardOut.push_back(t);
    vector<vector<char>> crossed(triples.size());
    for(unsigned mark:valid){
        unsigned ground=LOWORHIGH^mark;array<int,16> rem{};
        for(int j=2;j<16;j++)rem[j]=((mark>>j&1)?7:4)-deg[j];
        vector<unsigned> rootPool;
        for(unsigned i=0;i<boardOut.size();i++){
            bool ok=true;for(unsigned t=boardOut[i];t;t&=t-1)if(!rem[countr_zero(t)])ok=false;
            if(ok)rootPool.push_back(i);
        }
        for(unsigned s=ground;s;s=(s-1)&ground){
            unsigned t=ground^s;if(s>=t||ww[s].empty()||ww[t].empty())continue;
            for(unsigned j:ww[s])for(unsigned k:ww[t]){
                if(++count.stars>starLimit){paused=true;return count;}
                array<unsigned short,8> set;for(int i=0;i<4;i++){set[i]=allWings[j][i];set[i+4]=allWings[k][i];}
                for(auto ix:set)if(crossed[ix].empty()&&!boardOut.empty()){
                    auto& arr=crossed[ix];arr.resize(boardOut.size());
                    for(unsigned l=0;l<boardOut.size();l++)arr[l]=compatible(triples[ix]|P,boardOut[l],base);
                }
                Family pool;for(unsigned l:rootPool){bool ok=true;for(auto ix:set)if(!crossed[ix][l]){ok=false;break;}
                    if(ok)pool.push_back(boardOut[l]);}
                if(pool.size()<7)continue;
                Family h=base;for(auto ix:set)h.push_back(triples[ix]|P);
                if(close(h,pool,rem,7)||paused)return count;
            }
        }
    }
    return count;
}
int main(int argc,char**argv){
    int first=argc>1?stoi(argv[1]):1,last=argc>2?stoi(argv[2]):100000;
    if(argc>3)nodeLimit=stoull(argv[3]);if(argc>4)starLimit=stoull(argv[4]);
    init();ifstream fs("n27/sevenbase.txt"),fc("n27/sevenpair16.log");
    Family seven;unsigned z;while(fs>>z)seven.push_back(z);if(seven.size()!=7)return 1;
    string line;unsigned covered=0,open=0,found=0;unsigned long long stars=0,total=0;
    while(getline(fc,line)){
        istringstream is(line);unsigned ix,u,v;string word;is>>ix>>u>>v>>word;if(ix<first||ix>last)continue;
        Family h=seven;while(is>>z)if(find(h.begin(),h.end(),z)==h.end())h.push_back(z);
        if(h.size()!=12)return 2;nodes=0;paused=false;witness.clear();auto ct=test(h);
        covered++;total+=nodes;stars+=ct.stars;
        if(paused||!witness.empty()){
            if(paused)open++;else found++;
            cout<<ix<<" "<<(paused?"unfinished":"witness")<<" "<<ct.marks<<" "<<ct.wings<<" "<<ct.stars<<" "<<nodes;
            for(auto r:witness)cout<<" "<<r;cout<<"\n";cout.flush();if(found)break;
        }
        if(covered%250==0){cerr<<"through "<<ix<<" cases "<<covered<<" unfinished "<<open<<" stars "<<stars<<" nodes "<<total<<"\n";cerr.flush();}
    }
    cerr<<"complete "<<covered<<" unfinished "<<open<<" witnesses "<<found<<" star placements "<<stars<<" nodes "<<total<<"\n";
}
