#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <filesystem>
#include <fstream>
#include <map>
#include <sstream>
#include <vector>

// A common invariant for a triple link on arbitrary labels, including bit 17.
static std::vector<int> shore_key(const std::vector<unsigned>& f) {
    std::array<int,18> d{};
    for(auto a:f)for(unsigned z=a;z;z&=z-1)++d[std::countr_zero(z)];
    std::vector<int> ans;
    for(auto a:f){
        std::array<int,3> ds{};int i=0;
        for(unsigned z=a;z;z&=z-1)ds[i++]=d[std::countr_zero(z)];
        std::sort(ds.begin(),ds.end());int e=0,t=0;
        for(auto b:f){int n=std::popcount(a&b);e+=(n==0);t+=(n==2);}
        ans.push_back((((16*ds[0]+ds[1])*16+ds[2])*16+e)*16+t);
    }
    std::sort(ans.begin(),ans.end());
    return ans;
}

struct ShoreCapMap {
    using Shape=std::vector<unsigned>;
    using Table=std::map<std::vector<int>,int>;
    std::array<Table,11> exact,partial;
    explicit ShoreCapMap(const std::filesystem::path& root,int k) {
        for(int h=k;h>=6;--h){
            std::ifstream caps(root/("hidden_"+std::to_string(h)+".txt"));
            std::ifstream links(h<10?root/("all_low_"+std::to_string(h)+".txt"):
                root.parent_path()/"stars"/("eligible_"+std::to_string(h)+".txt"));
            if(!caps||!links)throw std::runtime_error("missing local degree ceilings");
            int expected,cap,index=-1;std::map<int,int> allowed;
            while(caps>>expected>>cap)allowed[expected]=cap;
            std::string line;std::vector<Shape> todo;
            while(std::getline(links,line)){
                ++index;if(!allowed.count(index))continue;
                std::stringstream text(line);Shape f;unsigned a;while(text>>a)f.push_back(a);
                auto key=shore_key(f);int value=allowed.at(index);
                // No non-split point of degree at least fifteen is present and
                // at a split point at most eight rows on this shore occur.
                if(h>=9)value=std::min(value,14);
                exact[h][key]=std::max(exact[h][key],value);
                partial[h][key]=std::max(partial[h][key],value);
                todo.push_back(f);
            }
            if(allowed.empty())throw std::runtime_error("empty local degree ceiling table");
            if(h>6)for(auto& f:todo){
                int parent=partial[h].at(shore_key(f));
                for(int i=0;i<h;i++){
                    Shape sub=f;sub.erase(sub.begin()+i);
                    auto& dst=partial[h-1][shore_key(sub)];
                    dst=std::max(dst,parent);
                }
            }
        }
    }
    bool lacks_incidence(const Shape&star,const Shape&other,int board,int cap,bool terminal)const{
        int total=std::min(15,cap);bool sixteen=cap==16;
        for(int j=0;j<board;j++){
            unsigned bit=1u<<j;Shape local;
            for(auto z:star)if(z&bit)local.push_back((z^bit)|(1u<<17));
            for(auto z:other)if(z&bit)local.push_back(z^bit);
            int h=local.size(),upper=16;
            if(h>=6){
                const auto& table=terminal?exact[h]:partial[h];
                auto it=table.find(shore_key(local));
                if(it==table.end())return true;
                upper=it->second;
            }
            total+=std::min(15,upper);sixteen|=(upper==16);
        }
        // The degree sum on the four root sites is 40+e+2t≤56,
        // since 1+e+t≤13 and t≤4. Total incidence is 228.
        return total+int(sixteen)<172;
    }
    std::array<int,18> site_ceiling(const Shape& star,const Shape& other,int board,int cap,bool terminal)const{
        std::array<int,18> ans;ans.fill(16);ans[17]=cap;
        for(int j=0;j<board;j++){
            unsigned bit=1u<<j;Shape z;
            for(auto a:star)if(a&bit)z.push_back((a^bit)|(1u<<17));
            for(auto a:other)if(a&bit)z.push_back(a^bit);
            if(z.size()<6)continue;
            const auto& tab=terminal?exact[z.size()]:partial[z.size()];auto it=tab.find(shore_key(z));
            ans[j]=it==tab.end()?0:it->second;
        }
        return ans;
    }
};
