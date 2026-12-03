// Every donor-only row has a complete q-slice; the p-only rows put lower
// bounds on the complementary eight cells. Enforce the resulting ternary
// relation on the coordinate injection before assigning the remaining labels.
struct SecondaryGate {
    using Mask=unsigned;using Pattern=std::array<uint64_t,40>;
    using Matrix=std::array<std::array<Mask,17>,17>;
    struct Constraint{int a,b,c;const Matrix* links;};
    std::array<int,(1<<17)> pos{};
    std::vector<Pattern> possible;
    std::map<std::pair<int,int>,Matrix> matrices;
    std::vector<Constraint> constraints;
    void load(){
        const char* f=getenv("SUNFLOWER_SECONDARY_ROWS");assert(f);std::ifstream in(f,std::ios::binary);assert(in);
        int s,q;while(in.read((char*)&s,4)){
            assert(in.read((char*)&q,4)&&s>0&&s<(1<<17)&&pop(s)==4&&pop(q)==1&&(s&q));
            if((s&-s)==q)pos[s]=possible.size();
            assert(pos[s]+pop((q-1)&s)==int(possible.size()));
            Pattern v;assert(in.read((char*)v.data(),sizeof(v)));possible.push_back(v);
        }
        assert(in.eof()&&possible.size()==9520);
    }
    const Matrix& edges(int q,int degree,std::array<int,3> tags){
        int raw=degree*512+64*tags[0]+8*tags[1]+tags[2];auto ix=std::make_pair(q,raw);
        auto it=matrices.find(ix);if(it!=matrices.end())return it->second;
        Matrix m{};for(int a=0;a<17;a++)for(int b=0;b<17;b++)if(a!=b&&(q&(1<<a|1<<b))==0){
            for(int c=0;c<17;c++)if(c!=a&&c!=b&&q!=(1<<c)){
                int s=q|(1<<a)|(1<<b)|(1<<c);std::array<std::pair<int,int>,3> ord{{{a,tags[0]},{b,tags[1]},{c,tags[2]}}};
                std::sort(ord.begin(),ord.end());int k=(degree-11)*512+64*ord[0].second+8*ord[1].second+ord[2].second;
                const Pattern& p=possible[pos[s]+pop((q-1)&s)];if((p[k/64]>>(k%64))&1u)m[a][b]|=1u<<c;
            }
        }
        return matrices.emplace(ix,m).first->second;
    }
    void prepare(int q,const Template& h,int u){
        constraints.clear();
        for(int r:h.f)if(!(r&(1<<u))){
            std::array<int,3> tags{};auto v=verts(r);for(int j=0;j<3;j++){
                int bit=1<<v[j];for(int other:h.f){int s=other&r;tags[j]+=(s==bit)+4*(s==(r^bit));}
            }
            constraints.push_back({v[0],v[1],v[2],&edges(q,h.d,tags)});
        }
    }
    bool reduce(const Template& h,int u,int q,const std::vector<int>& labels,const std::array<int,V>& mapping,std::array<int,V>& target){
        const unsigned physical=(1u<<17)-1;int locked=0;for(int x:labels)locked|=mapping[x];
        for(int x=0;x<h.span;x++)if(x!=u){
            if(std::find(labels.begin(),labels.end(),x)!=labels.end())target[x]&=mapping[x];
            else target[x]&=physical^q^locked;
            if(!target[x])return false;
        }
        bool changed=true;
        while(changed){
            changed=false;unsigned single=0;
            for(int x=0;x<h.span;x++)if(x!=u&&pop(target[x])==1){
                if(single&target[x])return false;single|=target[x];
            }
            for(int x=0;x<h.span;x++)if(x!=u&&pop(target[x])!=1){
                int prev=target[x];target[x]&=~single;changed|=prev!=target[x];if(!target[x])return false;
            }
            for(auto t:constraints){
                unsigned left=0,mid=0,right=0;
                for(unsigned aa=target[t.a];aa;aa&=aa-1){
                    int a=std::countr_zero(aa);
                    for(unsigned bb=target[t.b];bb;bb&=bb-1){
                        auto m=(*t.links)[a][std::countr_zero(bb)]&target[t.c];
                        if(m){left|=aa&-aa;mid|=bb&-bb;right|=m;}
                    }
                }
                if(!left)return false;
                changed|=target[t.a]!=int(left)||target[t.b]!=int(mid)||target[t.c]!=int(right);
                target[t.a]=left;target[t.b]=mid;target[t.c]=right;
            }
        }
        return true;
    }
};
