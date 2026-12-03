// Propagate each of the two literal stars into all sixteen cells of the other star's rows.
struct MirrorGate : LiteralGate {
    using Degrees=array<unsigned,3>;
    struct Key {uint64_t observation;int sig;uint8_t star;bool operator==(const Key&) const=default;};
    struct Hash{size_t operator()(const Key& x)const{return x.observation^(uint64_t(x.sig*4+x.star)*11400714819323198485ull);}};
    unordered_map<Key,Degrees,Hash> lookup;
    vector<Row> centreRows;
    void root(const vector<int>& F,int q){LiteralGate::root(F,q);lookup.clear();centreRows.clear();for(int t:F)centreRows.push_back(observe(F,t));}
    Degrees options(int sig,int star,uint64_t lower){
        Key k{lower,sig,uint8_t(star)};auto it=lookup.find(k);if(it!=lookup.end())return it->second;
        Degrees mask{};for(auto& c:cubes[sig][star])if(admits(c.cell,lower))for(int j=0;j<3;j++)mask[j]|=1u<<c.degrees[j];
        if(lookup.size()<800000)lookup.emplace(k,mask);return mask;
    }
    bool complete(const vector<int>& fixed,int D,int q,int dQ,const map<int,Row>& donor,const array<int,V>& mapping){
        vector<int> other(fixed.begin()+D,fixed.end());array<unsigned,V> domain;domain.fill((1u<<15)-(1u<<8));
        domain[countr_zero(unsigned(p))]=1u<<17;domain[countr_zero(unsigned(q))]=1u<<dQ;
        auto propagate=[&](const Row& r,const Perm& sites,const vector<int>& rows){
            int star=3;for(int i=0;i<3;i++)if(sites[i]==p)star=i;
            auto mask=options(r.sig,star,observations(rows,sites));
            for(int i=0;i<3;i++)if(!(domain[countr_zero(unsigned(sites[i]))]&=mask[i]))return false;
            return true;
        };
        for(auto& r:centreRows){
            Perm sites;for(int j=0;j<3;j++)sites[j]=1<<r.source[j];
            if(!propagate(r,sites,other))return false;
        }
        for(auto& [t,r]:donor){
            Perm sites;for(int j=0;j<3;j++)sites[j]=mapping[r.source[j]];
            if(!propagate(r,sites,without))return false;
        }
        int lo=0,hi=0;for(unsigned m:domain){lo+=countr_zero(m);hi+=bit_width(m)-1;}return lo<=220&&220<=hi;
    }
};
