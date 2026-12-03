// The known p-star and q-star fix 12 of 16 trace counts on each common row.
struct SharedGate55 {
    using U=uint64_t;
    using Mask=unsigned;
    using Weights=std::array<short,16>;
    struct Entry {int largestDisjoint=-1;std::array<Mask,16> paired{};};
    struct Edge {int left,right;const Entry* data;};
    std::unordered_map<U,Entry> shared;
    std::unordered_map<U,Weights> weights[2];
    std::array<Mask,V> degree{};
    int totalLoss=0;
    void load(const std::string& angles,const std::string& scores){
        if(!shared.empty())return;
        std::ifstream a(angles),s(scores);assert(a&&s);U key;int g;
        while(a>>key>>g){Entry e;e.largestDisjoint=g;for(int v=6;v<=15;v++)a>>e.paired[v];assert(shared.emplace(key,e).second);}
        int kind,d,w;Weights absent;absent.fill(-1);
        while(s>>kind>>key>>d>>w){auto& v=weights[kind].try_emplace(key,absent).first->second;assert(v[d]<0);v[d]=w;}
        assert(!shared.empty()&&a.eof()&&s.eof());
    }
    Mask mask(int kind,U key) const{
        auto it=weights[kind].find(key);if(it==weights[kind].end())return 0;
        Mask m=0;for(int v=6;v<=15;v++)if(it->second[v]>=0)m|=1u<<v;return m;
    }
    bool anchors(const Anchor16& root,const Template& h,int u,const std::array<int,V>& mapping,int q,
                 const std::array<ThirdStars::Slice,V>& first,const std::array<ThirdStars::Slice,V>& second,
                 const std::array<int,V>& fm,const std::array<int,V>& sm){
        totalLoss=0;degree.fill((1u<<16)-(1u<<6));
        degree[std::countr_zero(unsigned(p))]=1u<<16;degree[std::countr_zero(unsigned(q))]=1u<<h.d;
        std::vector<Edge> edges;
        for(int t:h.f)if(t&(1<<u)){
            int v0=-1,v1=-1,pair=0;
            for(int x:verts(t^(1<<u)))pair|=mapping[x];
            const auto& row=root.root.at(root.byMask[pair|q]);assert(row.triple==(pair|q));
            for(int x:verts(t^(1<<u))){
                int y=std::countr_zero(unsigned(mapping[x]));if(y==row.sites[1])v0=x;else if(y==row.sites[2])v1=x;
                auto key=ThirdStars::partial(first[y],second[x],fm[y],sm[x]);degree[y]&=mask(1,key);
                if(!degree[y])return false;
            }
            assert(v0>=0&&v1>=0);std::array<int,4> counts{};
            for(int e:h.f)if(!(e&(1<<u)))counts[((e>>v0)&1)+2*((e>>v1)&1)]++;
            U key=row.tag;for(int n:counts)key=32*key+n;
            auto it=shared.find(key);if(it==shared.end())return false;
            edges.push_back({row.sites[1],row.sites[2],&it->second});totalLoss+=19-std::min(19,it->second.largestDisjoint);
        }
        bool changed=true;
        while(changed){
            changed=false;for(auto e:edges){Mask l=0,r=0;
                for(unsigned v=degree[e.left];v;v&=v-1){auto bit=v&-v;auto possible=e.data->paired[std::countr_zero(bit)]&degree[e.right];
                    if(possible){l|=bit;r|=possible;}}
                if(!l||!r)return false;changed|=(l!=degree[e.left]||r!=degree[e.right]);degree[e.left]=l;degree[e.right]=r;
            }
        }
        int mi=0,ma=0;for(unsigned m:degree){mi+=std::countr_zero(m);ma+=std::bit_width(m)-1;}
        return mi<=220&&220<=ma;
    }
    bool complete(const Template& h,int u,const std::array<int,V>& mapping,int q,int W,
                  const std::array<ThirdStars::Slice,V>& first,const std::array<ThirdStars::Slice,V>& second,const std::array<int,V>& fm){
        std::array<int,V> original;original.fill(-1);
        for(int x=0;x<h.span;x++)if(x!=u)original[std::countr_zero(unsigned(mapping[x]))]=x;
        ThirdStars::Slice empty;std::array<int,226> dp,next;dp.fill(-50000);dp[0]=0;int k=0;
        int goal=220-16-h.d;
        for(int y=0;y<V-1;y++)if((1<<y)!=q){
            int x=original[y];U key=x<0?ThirdStars::key(first[y],empty,0):ThirdStars::mappedKey(first[y],second[x],fm[y],mapping);
            auto it=weights[0].find(key);if(it==weights[0].end())return false;
            next.fill(-50000);for(int n=6*k;n<=15*k&&n<=goal;n++)if(dp[n]>=0){
                for(unsigned vs=degree[y];vs;vs&=vs-1){int v=std::countr_zero(vs);if(it->second[v]>=0)next[n+v]=std::max(next[n+v],dp[n]+it->second[v]);}}
            dp=next;k++;
        }
        return dp[goal]>=12216-W;
    }
};
