// Read the complete DIMACS and independently validate all selector pair and triple bans.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Mask = unsigned;
using Id = std::uint64_t;

bool sunflower(Mask a, Mask b, Mask c) {
    return (a & b) == (b & c) && (b & c) == (a & c);
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    std::ifstream in(argv[1]), board(argv[2]);
    std::vector<Mask> core, pool, touch;
    int k, n;
    if (!(board >> k)) return 2;
    for (int i=0; i<k; ++i) { Mask a; board >> a; core.push_back(a); }
    if (!(board >> n)) return 2;
    for (int i=0; i<n; ++i) {
        Mask a, t=0; board >> a; pool.push_back(a);
        for (int j=0; j<k; ++j) if (std::popcount(a & core[j]) >= 2) t |= 1u << j;
        touch.push_back(t);
    }
    std::set<Mask> actual(pool.begin(),pool.end()), independent;
    for (Mask a=0; a<(1u<<19); ++a) {
        if (std::popcount(a)!=4 || std::find(core.begin(),core.end(),a)!=core.end()) continue;
        bool blocked=false, near=false;
        for (int i=0; i<k; ++i) {
            if (std::popcount(a & core[i])>=2) near=true;
            for (int j=0; j<i; ++j) if (sunflower(a,core[i],core[j])) blocked=true;
        }
        if (near && !blocked) independent.insert(a);
    }
    if (independent != actual || int(actual.size()) != n) throw std::runtime_error("selector list");
    char p; std::string cnf; int vars, lines;
    if (!(in>>p>>cnf>>vars>>lines) || p!='p' || cnf!="cnf") return 2;
    std::vector<Id> observed2,observed3,expected2,expected3;
    auto key=[n](int i,int j,int z) { return (Id(i)*(n+1)+j)*(n+1)+z; };
    for (int row=0; row<lines; ++row) {
        int v,count=0,sel[3]{}; bool pure=true;
        while (in>>v && v) {
            if (v>0 || v < -n || count==3) pure=false;
            if (count<3) sel[count]=-v;
            ++count;
        }
        if (!in) throw std::runtime_error("short DIMACS");
        if (!pure || count<2) continue;
        std::sort(sel,sel+count);
        if (count==2) observed2.push_back(key(sel[0],sel[1],0));
        else observed3.push_back(key(sel[0],sel[1],sel[2]));
    }
    std::vector<std::vector<bool>> legal(n,std::vector<bool>(n,true));
    for (int i=0;i<n;++i) for(int j=i+1;j<n;++j) {
        bool ban=touch[i]==touch[j] && std::popcount(touch[i])==1 && std::popcount(pool[i]&pool[j])<=1;
        for (auto a:core) if (sunflower(a,pool[i],pool[j])) ban=true;
        if (ban) { legal[i][j]=false; expected2.push_back(key(i+1,j+1,0)); }
    }
    for (int i=0;i<n;++i) for (int j=i+1;j<n;++j) if (legal[i][j])
        for (int z=j+1;z<n;++z) if (legal[i][z] && legal[j][z] && sunflower(pool[i],pool[j],pool[z]))
            expected3.push_back(key(i+1,j+1,z+1));
    std::sort(observed2.begin(),observed2.end()); std::sort(observed3.begin(),observed3.end());
    if (expected2!=observed2 || expected3!=observed3) throw std::runtime_error("selector ban mismatch");
    std::cout << n << " selectors, " << expected2.size() << " pair clauses, "
              << expected3.size() << " triple clauses match literal exhaustive tests\n";
}
