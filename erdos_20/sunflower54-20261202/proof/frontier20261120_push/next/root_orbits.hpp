// Enumerate every permutation of the first star fixing its two distinguished sites.
struct RootOrbits {
    struct Perm {std::array<int,V> image;int moved;};
    std::vector<Perm> group;
    std::array<int,full+1> cache;
    void build(const std::vector<int>& triples,int marked){
        group.clear();cache.fill(-1);
        std::array<int,V> deg{},map;map.fill(-1);
        int pairs[V][V]={};
        std::array<bool,full+1> member{};
        for(int r:triples){
            member[r]=true;for(int a:verts(r)){++deg[a];for(int b:verts(r))++pairs[a][b];}
        }
        map[marked]=marked;map[V-1]=V-1;
        auto visit=[&](auto&& self,int domain,int range)->void{
            if(!domain){
                int moved=0;for(int a=0;a<V;a++)if(map[a]!=a)moved|=1<<a;
                group.push_back({map,moved});return;
            }
            int best=-1,targets=0,sz=V+1;
            for(int a:verts(domain)){
                int options=0;
                for(int b:verts(range)){
                    if(deg[a]!=deg[b])continue;
                    bool good=true;
                    for(int j=0;j<V;j++)if(map[j]>=0 && pairs[a][j]!=pairs[b][map[j]]){good=false;break;}
                    if(good)options|=1<<b;
                }
                int n=pop(options);if(n<sz){best=a;targets=options;sz=n;}
            }
            for(int b:verts(targets)){
                bool good=true;
                for(int j=0;j<V&&good;j++)if(map[j]>=0)
                    for(int k=0;k<j;k++)if(map[k]>=0 && member[(1<<best)|(1<<j)|(1<<k)]!=member[(1<<b)|(1<<map[j])|(1<<map[k])]){good=false;break;}
                if(good){map[best]=b;self(self,domain^(1<<best),range^(1<<b));map[best]=-1;}
            }
        };
        int domain=full^p^(1<<marked);visit(visit,domain,domain);
        assert(!group.empty());
    }
    int choices(int available){
        int& out=cache[available];if(out!=-1)return out;
        out=available;
        for(const auto& g:group)if(!(g.moved&~available)){
            for(int a=out;a;a&=a-1){
                int x=std::countr_zero(unsigned(a));
                if(g.image[x]<x)out^=1<<x;
            }
        }
        return out;
    }
};
