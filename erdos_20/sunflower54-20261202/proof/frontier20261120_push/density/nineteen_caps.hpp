#pragma once
#include "shore_cap_map.hpp"
#include <set>

// This table is computed on a full seventeen-site board for a nineteen-root.
// It includes split ambient links, including degrees fifteen and sixteen.
struct NineteenCaps {
    using Masks=std::vector<unsigned>;
    using Key=std::vector<int>;
    std::array<std::map<Key,int>,17> complete,partial,max_shore_degree;
    int minimum=7;
    NineteenCaps(const std::filesystem::path& root,int k,const std::set<int>* peak=nullptr){
        std::array<std::map<int,int>,17> val;
        const auto extended=root/"nineteen_link_caps_extended.txt";
        if(std::filesystem::exists(extended))minimum=2;
        std::ifstream capfile(minimum==2?extended:root/"nineteen_link_caps.txt");
        int h,i,d;while(capfile>>h>>i>>d)val[h][i]=d;
        if(val[k].empty())throw std::runtime_error("empty upper bounds");
        for(h=k;h>=minimum;--h){
            auto p=h<=9?root/("all_low_"+std::to_string(h)+".txt"):
                root.parent_path()/"stars"/("eligible_"+std::to_string(h)+".txt");
            std::ifstream in(p);if(!in)throw std::runtime_error("missing catalogue");
            int id=-1;std::string line;std::vector<Masks> saved;
            while(std::getline(in,line)){
                ++id;if(!val[h].count(id)||(h==k&&peak&&!peak->count(id)))continue;
                std::stringstream s(line);unsigned x;Masks link;while(s>>x)link.push_back(x);
                auto key=shore_key(link);int cap=val[h].at(id);
                complete[h][key]=std::max(complete[h][key],cap);
                max_shore_degree[h][key]=std::max(max_shore_degree[h][key],h);
                partial[h][key]=std::max(partial[h][key],cap);
                saved.push_back(link);
            }
            for(auto& link:saved){
                auto key=shore_key(link);int top=partial[h].at(key),shore_max=max_shore_degree[h].at(key);
                for(i=0;i<h;i++){
                    auto sub=link;sub.erase(sub.begin()+i);auto key1=shore_key(sub);auto& cap=partial[h-1][key1];
                    auto& sm=max_shore_degree[h-1][key1];sm=std::max(sm,shore_max);
                    cap=std::max(cap,top);
                }
            }
        }
    }
    std::array<int,18> upper(const Masks& K,const Masks& chosen,int board,int d,bool terminal)const{
        std::array<int,18> caps{};caps.fill(16);caps[17]=d;
        for(int i=0;i<board;i++){
            unsigned bit=1u<<i;Masks L;
            for(unsigned q:K)if(q&bit)L.push_back((q^bit)|(1u<<17));
            for(unsigned q:chosen)if(q&bit)L.push_back(q^bit);
            int h=L.size();if(h<minimum)continue;
            const auto& tab=terminal?complete[h]:partial[h];auto it=tab.find(shore_key(L));
            caps[i]=it==tab.end()?0:it->second;
        }
        return caps;
    }
    unsigned saturated(const Masks& star,const Masks& others,int board)const{
        unsigned saturated=0;
        for(int i=0;i<board;i++){
            unsigned b=1u<<i;Masks link;
            for(unsigned r:star)if(r&b)link.push_back((r^b)|(1u<<17));
            for(unsigned r:others)if(r&b)link.push_back(r^b);
            if(int(link.size())<minimum)continue;
            auto& d=max_shore_degree[link.size()];auto it=d.find(shore_key(link));
            if(it!=d.end()&&int(link.size())==it->second)saturated|=b;
        }
        return saturated;
    }
};
