// Independent one-center profile test. Fix two complete seven-links first.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using Mask=unsigned;
using Family=std::vector<Mask>;
constexpr Mask P=1u<<16, full=(1u<<16)-1;
bool valid(Mask x, const Family& f) {
    for (unsigned i=0;i<f.size();++i) {
        auto common=x&f[i];
        if(std::popcount(common)>2) return false;
        for(unsigned j=0;j<i;++j) if((x&f[j])==common && (f[i]&f[j])==common) return false;
    }
    return true;
}
std::vector<Mask> bits(Mask s) {
    std::vector<Mask> out;
    while(s){out.push_back(s&-s);s&=s-1;}return out;
}
using Wing=std::array<Mask,4>;
using Count=std::uint64_t;
struct Totals {Count boards=0,small=0,haswing=0,joins=0,open=0;int maximum=0;};
void examine(Family fixed,Totals& t,int id,std::ostream* joined){
    Mask used=0;for(auto r:fixed)used|=r;
    ++t.boards;if(std::popcount(used)>16)return;
    ++t.small;
    auto labels=bits(used);Family h;for(auto r:fixed){Mask s=0;for(unsigned j=0;j<labels.size();++j)if(r&labels[j])s|=1u<<j;h.push_back(s);}
    if(labels[0]!=1||labels[1]!=2||h.size()!=12)throw 1;
    static std::array<bool,1<<16> present;
    present.fill(false);Family tri;
    for(auto a:bits(full^3))for(auto b:bits((a-1)&~3u))for(auto c:bits((b-1)&~3u)){
        Mask s=a|b|c;if(valid(s|P,h)){present[s]=true;tri.push_back(s);}
    }
    std::sort(tri.begin(),tri.end());
    std::vector<std::pair<Mask,Wing>> wings;
    for(unsigned i=0;i<tri.size();++i)for(unsigned j=i+1;j<tri.size();++j){
        auto a=tri[i],b=tri[j],u=a|b;if(std::popcount(a&b)!=1)continue;
        for(auto k:bits((full^3)&~u))for(auto x:bits(a&~b))for(auto y:bits(b&~a)){
            Mask c=k|x|y,d=k|(a^b^x^y);
            if(c<=b || d<=c || !present[c] || !present[d])continue;
            wings.emplace_back(u|k,Wing{a|P,b|P,c|P,d|P});
        }
    }
    t.haswing+=!wings.empty();
    for(unsigned i=0;i<wings.size();++i)for(unsigned j=0;j<i;++j){
        if(wings[i].first&wings[j].first)continue;
        ++t.joins;Mask high=full^(wings[i].first|wings[j].first);
        Family f=h;
        for(auto x:wings[i].second)f.push_back(x);
        for(auto x:wings[j].second)f.push_back(x);
        if(joined){*joined<<id<<' '<<high;for(auto x:f)*joined<<' '<<x;*joined<<'\n';}
        std::array<int,17> quota{};
        for(int j=0;j<17;++j){
            quota[j]=j==16?8:((high>>j&1)?7:6);
            for(auto s:f)quota[j]-=bool(s&(1u<<j));
        }
        if(*std::min_element(quota.begin(),quota.end())<0)continue;
        Mask allowed=0;
        for(int j=2;j<16;++j)if(quota[j]>0)allowed|=1u<<j;
        int available=0;
        for(Mask x=allowed;x;x=(x-1)&allowed)
            if(std::popcount(x)==4 && valid(x,f))++available;
        t.maximum=std::max(t.maximum,available);
        if(available>=7)++t.open;
    }
}
int main(int argc,char**argv){
    if(argc!=5 && argc!=6)return 2;
    std::ofstream joins;
    if(argc==6){joins.open(argv[5]);if(!joins)return 2;}
    Family star;std::ifstream base(argv[1]),boards(argv[2]);Mask x;for(int i=0;i<7;++i){base>>x;star.push_back(x);}
    int first=std::stoi(argv[3]),last=std::stoi(argv[4]);Totals t;std::string line;
    while(std::getline(boards,line)){
        std::istringstream in(line);int id,d,e;std::string flag;in>>id>>d>>e>>flag;
        if(id<first || id>last)continue;
        Family f=star;while(in>>x)if(std::find(f.begin(),f.end(),x)==f.end())f.push_back(x);
        examine(f,t,id,argc==6?&joins:nullptr);
        if(id%500==0)std::cerr<<"through "<<id<<" joined stars "<<t.joins<<" unresolved "<<t.open<<std::endl;
    }
    std::cout<<"boards "<<t.boards<<" fit within 16 "<<t.small<<" one wing "<<t.haswing<<" disjoint wing joins "<<t.joins
             <<" maximum individually available "<<t.maximum<<" unresolved "<<t.open<<std::endl;
}
