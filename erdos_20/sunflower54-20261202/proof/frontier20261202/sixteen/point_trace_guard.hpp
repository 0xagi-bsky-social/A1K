// For every surviving embedding of the complete sixteen-star, each projected
// outside p-row has to coexist with all pairs of p-free neighborhood rows.
struct PointTraceGuard{
    using W=unsigned long long;using Bits=std::vector<W>;
    Bits full;std::vector<std::vector<unsigned>> patterns;
    std::array<Bits,1<<13> incidence;
    int k;
    explicit PointTraceGuard(int k):k(k){
        const char* path=getenv("SUNFLOWER_POSITIVE_PATTERNS");assert(path);std::ifstream f(path);assert(f);std::string l;
        while(std::getline(f,l)){std::istringstream in(l);std::vector<unsigned> p;unsigned x;while(in>>x)p.push_back(x);assert(p.size()==16-k);patterns.push_back(p);}
        int count=(patterns.size()+63)/64;assert(count);full.assign(count,~W(0));
        if(patterns.size()%64)full.back()=(W(1)<<(patterns.size()%64))-1;
        for(auto& z:incidence)z.assign(count,0);
        for(unsigned i=0;i<patterns.size();i++)for(auto t:patterns[i]){assert(t<(1u<<13)&&std::popcount(t)<=2);incidence[t][i/64]|=W(1)<<(i%64);}
    }
    bool add(Bits& active,const std::vector<unsigned>& H,unsigned row)const{
        auto remove=[&](unsigned mask){auto& marks=incidence[mask];for(unsigned j=0;j<active.size();j++)active[j]&=~marks[j];};
        for(int h=k;h<int(H.size());h++){unsigned t=H[h],c=t&row;int n=std::popcount(c);assert(n);
            if(n>2)continue;remove(c);if(n==1)for(unsigned z=8191u&~(t|row);z;z&=z-1)remove(c|(z&-z));
        }return std::any_of(active.begin(),active.end(),[](W v){return bool(v);});
    }
    bool hall(const Bits& live,const std::vector<unsigned>& H)const{
        const int n=H.size(),l=16-k;assert(n==19);
        for(int h=0;h<int(live.size());h++)for(W curr=live[h];curr;curr&=curr-1){
            const auto& trace=patterns[64*h+std::countr_zero(curr)];std::array<unsigned,16> nbs{};
            for(int j=0;j<l;j++)for(int t=k;t<n;t++)if(!(trace[j]&H[t]))nbs[j]|=1u<<(t-k);
            std::array<unsigned,1<<8> unions;unions[0]=0;assert(l<=8);bool good=true;
            for(int mask=1;mask<(1<<l);mask++){
                unions[mask]=unions[mask&(mask-1)]|nbs[std::countr_zero(unsigned(mask))];
                if(std::popcount(unions[mask])+1<std::popcount(unsigned(mask))){good=false;break;}}
            if(good)return true;
        }return false;
    }
};
