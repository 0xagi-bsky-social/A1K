// A nonnegative Lagrange multiplier prices the known global degree deficit.
// For each third site the table bounds its weight minus a price times its deficit.
struct PartialMarkPrices {
    using Key=unsigned long long;
    static constexpr int missing=-100000;
#ifdef ROLE_PRICES
    static constexpr int count=8;
    static constexpr std::array<int,count> price{0,24,96,512,24,24,160,32};
    static constexpr std::array<int,count> a{1,1,1,1,0,0,1,0},b{0,0,0,0,1,0,2,1},c{0,0,0,0,0,1,2,1};
#else
    static constexpr int count=4;
    static constexpr std::array<int,count> price{0,24,96,512};
#endif
    using Cost=std::array<int,count>;
    std::unordered_map<Key,Cost> entry[2];
    static Cost absent(){Cost c;c.fill(missing);return c;}
    void add(int kind,Key key,int d,int w,int upper,int centerDegree,int centerWeight,int first=0,int second=0){
        if(d==centerDegree)w=std::min(w,centerWeight);
        auto& dest=entry[kind].try_emplace(key,absent()).first->second;
        for(int j=0;j<count;j++){
#ifdef ROLE_PRICES
            int objective=a[j]*w+b[j]*first+c[j]*second;
#else
            int objective=w;
#endif
            dest[j]=std::max(dest[j],objective-price[j]*(upper-d));
        }
    }
    const Cost& get(int kind,Key key) const{
        static const Cost empty=absent();
        auto it=entry[kind].find(key);
        return it==entry[kind].end()?empty:it->second;
    }
    static bool update(Cost& sum,const Cost& old,const Cost& fresh,const Cost& floor){
        for(int j=0;j<count;j++){
            sum[j]+=fresh[j]-old[j];
            if(sum[j]<floor[j])return false;
        }
        return true;
    }
};
