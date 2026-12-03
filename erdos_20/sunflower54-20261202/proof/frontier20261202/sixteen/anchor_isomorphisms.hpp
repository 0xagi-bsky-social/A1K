// Enumerate the same increasing-lexicographic graph isomorphisms as full
// coordinate permutations followed by equality of the two labeled graphs.
struct AnchorIsomorphisms {
    using Rows=std::vector<int>;using Maps=std::vector<Rows>;
    std::map<std::pair<Rows,Rows>,Maps> cache;
    const Maps& get(Rows source,Rows target,const Rows& labels,const Rows& images){
        std::sort(source.begin(),source.end());std::sort(target.begin(),target.end());
        auto [it,fresh]=cache.try_emplace({source,target});if(!fresh)return it->second;
        auto& result=it->second;
        auto adjacency=[](const Rows& edges){
            std::array<unsigned,18> nb{};for(int t:edges){assert(std::popcount(unsigned(t))==2);
                for(int b=t;b;b&=b-1)nb[std::countr_zero(unsigned(b))]|=(t^(b&-b));}
            return nb;
        };
        auto lhs=adjacency(source),rhs=adjacency(target);Rows cur;
        auto dfs=[&](auto&& f,unsigned used){
            if(cur.size()==labels.size()){result.push_back(cur);return;}
            int x=labels[cur.size()];
            for(int y:images)if(!(used>>y&1)&&std::popcount(lhs[x])==std::popcount(rhs[y])){
                bool match=true;for(int k=0;k<int(cur.size());k++)if((lhs[x]>>labels[k]&1)!=(rhs[y]>>cur[k]&1)){match=false;break;}
                if(match){cur.push_back(y);f(f,used|(1u<<y));cur.pop_back();}
            }
        };dfs(dfs,0);return result;
    }
};
