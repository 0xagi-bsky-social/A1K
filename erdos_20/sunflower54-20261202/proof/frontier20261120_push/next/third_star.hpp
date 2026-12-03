// A necessary condition on the projection of a third complete point link
// onto its two distinguished neighbours. Collisions only enlarge the table.
struct ThirdStars {
    struct Slice {
        unsigned mask=0;
        int deg[V]={};
        std::vector<int> edges;
        void add(int e){
            auto ab=verts(e);assert(ab.size()==2);
            edges.push_back(e);++deg[ab[0]];++deg[ab[1]];mask|=e;
        }
    };
    struct Score {int d,w;};
    std::unordered_map<unsigned long long,std::vector<Score>> possible;
    std::unordered_set<unsigned long long> coarse;
    static unsigned long long mix(unsigned long long x){
        x+=0x9e3779b97f4a7c15ull;
        x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;
        x=(x^(x>>27))*0x94d049bb133111ebull;
        return x^(x>>31);
    }
#ifdef FAST_SIGNATURES
    static unsigned long long component(int x){
        static const auto table=[](){std::array<unsigned long long,2048> t{};
            for(unsigned i=0;i<t.size();i++)t[i]=mix(i);return t;}();
        return unsigned(x)<table.size()?table[x]:mix(x);
    }
    static unsigned long long mappedKey(const Slice& a,const Slice& b,int marks,const std::array<int,V>& mapping){
        int code[V]{},active=a.mask|marks;
        for(int t=active;t;t&=t-1){int i=std::countr_zero(unsigned(t));code[i]=a.deg[i]+9*((marks>>i)&1);}
        for(int t=b.mask;t;t&=t-1){int i=std::countr_zero(unsigned(t)),bit=mapping[i];
            active|=bit;code[std::countr_zero(unsigned(bit))]+=3*b.deg[i];}
        unsigned long long h=0;
        for(int t=active;t;t&=t-1)h+=component(++code[std::countr_zero(unsigned(t))]);
        for(int r:a.edges){auto u=code[std::countr_zero(unsigned(r))],v=code[std::bit_width(unsigned(r))-1];
            if(u>v)std::swap(u,v);h+=component(32+u*32+v);}
        for(int r:b.edges){auto l=mapping[std::countr_zero(unsigned(r))],k=mapping[std::bit_width(unsigned(r))-1];
            int u=code[std::countr_zero(unsigned(l))],v=code[std::countr_zero(unsigned(k))];
            if(u>v)std::swap(u,v);h+=component(1056+u*32+v);}
        return h;
    }
#endif
    static unsigned long long key(const Slice& a,const Slice& b,int marked){
        int code[V]={};unsigned long long h=0;
        for(int t=(a.mask|b.mask|marked);t;t&=t-1){
            int i=std::countr_zero(unsigned(t));
            code[i]=1+a.deg[i]+3*b.deg[i]+9*((marked>>i)&1);
            h+=mix(code[i]);
        }
        auto process=[&](const Slice& s,int color){
            for(int r:s.edges){
                int i=std::countr_zero(unsigned(r));int j=std::bit_width(unsigned(r))-1;
                int u=code[i],v=code[j];if(u>v)std::swap(u,v);
                h+=mix(32+color*1024+u*32+v);
            }
        };
        process(a,0);process(b,1);return h;
    }
    static unsigned long long partial(const Slice& a,const Slice& b,int markedA,int markedB){
        static const Slice empty{};
        return mix(key(a,empty,markedA))+mix(7+key(b,empty,markedB));
    }
    void build(const std::vector<Template>& all,int lo,int hi){
        std::unordered_map<unsigned long long,std::map<int,int>> best;
        std::set<int> supplied;
        for(auto& h:all)if(h.span<V && lo<=h.d && h.d<=hi){
            supplied.insert(h.d);int w=3*h.d*h.d;
            for(int i=0;i<h.d;i++)for(int j=0;j<i;j++){
                int u=pop(h.f[i]&h.f[j]);if(u==0)w+=6;if(u==2)w-=2;
            }
            for(int u=0;u<h.span;u++)for(int v=0;v<h.span;v++)if(u!=v){
                Slice a,b;int marked=0,uv=(1<<u)|(1<<v);
                for(int r:h.f){
                    int t=r&uv;
                    if(t==uv)marked|=r^t;
                    else if(t==(1<<u))a.add(r^t);else if(t==(1<<v))b.add(r^t);
                }
                coarse.insert(partial(a,b,marked,marked));
                int& top=best[key(a,b,marked)][h.d];top=std::max(w,top);
            }
        }
        for(int d=lo;d<=hi;++d)assert(supplied.count(d));
        for(auto& [k,m]:best)for(auto [d,w]:m)possible[k].push_back({d,w});
    }
    int ceiling(const Slice& a,const Slice& b,int marked,int low,int high) const{
        auto it=possible.find(key(a,b,marked));if(it==possible.end())return -1;
        int w=-1;for(auto s:it->second)if(s.d>=low&&s.d<=high)w=std::max(w,s.w);
        return w;
    }
};
