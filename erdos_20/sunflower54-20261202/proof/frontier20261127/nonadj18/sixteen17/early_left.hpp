// Candidate traces of the mobile six-site side. P9 is P10 with one deleted face.
struct LeftScreen {
    size_t count;
    vector<M> traces;vector<W> all;
    map<int,vector<W>> incidence;
    unordered_map<M,vector<W>> legal;
    map<vector<M>,vector<M>> pass;
    vector<M> fixed;
    LeftScreen(int n,const vector<M>& first):fixed(first){
        traces.push_back(0);for(int size=1;size<=4;size++){
            auto subsets=[&](auto&& self,int h,int left,M m)->void{
                if(!left){traces.push_back(m);return;}
                for(int x=h;x<=n-left;x++)self(self,x+1,left-1,m|(1u<<x));
            };subsets(subsets,0,size,0);
        }
        count=(traces.size()+63)/64;all=vector<W>(count,~W(0));if(traces.size()%64)all.back()=(W(1)<<(traces.size()%64))-1;
        for(int x=0;x<n;x++){
            auto& b=incidence[x];b.assign(count,0);
            for(size_t j=0;j<traces.size();j++)if((traces[j]>>x)&1)b[j/64]|=W(1)<<(j%64);
        }
    }
    const vector<W>& viable(M b){
        auto [p,fresh]=legal.try_emplace(b);if(!fresh)return p->second;auto& ok=p->second;ok=all;
        for(M a:fixed){
            auto forbidden=all;
            for(M x=a&b;x;x&=x-1){const auto& by=incidence[countr_zero(x)];for(size_t j=0;j<count;j++)forbidden[j]&=by[j];}
            for(M x=a^b;x;x&=x-1){const auto& by=incidence[countr_zero(x)];for(size_t j=0;j<count;j++)forbidden[j]&=~by[j];}
            for(size_t j=0;j<count;j++)ok[j]&=~forbidden[j];
        }
        return ok;
    }
    const vector<M>& candidates(const vector<M>& faces,const vector<W>& tens){
        auto [p,fresh]=pass.try_emplace(faces);if(!fresh)return p->second;
        vector<W> yes(count);vector<const vector<W>*> faceBits;for(auto f:faces)faceBits.push_back(&viable(f));
        for(W design:tens){
            auto zero=all;vector<W> one(count);
            for(W u=design;u;u&=u-1){auto& v=*faceBits[countr_zero(u)];
                for(size_t j=0;j<count;j++){one[j]=(one[j]&v[j])|(zero[j]&~v[j]);zero[j]&=v[j];}
            }
            for(size_t j=0;j<count;j++)yes[j]|=zero[j]|one[j];
        }
        auto& out=p->second;
        for(size_t j=0;j<count;j++)for(W z=yes[j];z;z&=z-1)out.push_back(traces[64*j+countr_zero(z)]);
        return out;
    }
};
