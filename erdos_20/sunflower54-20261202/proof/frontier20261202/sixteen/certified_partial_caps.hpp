// Every donor-only row has a complete q-slice; the p-only rows put lower
// bounds on the complementary eight cells. Enforce the resulting ternary
// relation on the coordinate injection before assigning the remaining labels.
struct SecondaryGate {
    using Mask=unsigned;using Pattern=std::array<unsigned char,2560>;
    using Matrix=std::array<std::array<Mask,17>,17>;
    struct Relation{Matrix live{};unsigned char upper[17][17][17]{},one[3][17]{},two[3][17][17]{};};
    struct Constraint{int row,a,b,c;const Relation* graph;};
    std::array<int,(1<<17)> pos{};
    std::array<int,1<<17> rowLimit{};std::vector<Pattern> possible;std::vector<int> rowData;int forQ=-1;std::array<int,(1<<17)> at{},early{};int earlyTotal=0;
    std::map<std::pair<int,int>,Relation> matrices;
    std::vector<Constraint> constraints;
    void load(){
        const char* f=getenv("SUNFLOWER_SECONDARY_ROWS");assert(f);std::ifstream in(f,std::ios::binary);assert(in);
        int count=0;assert(in.read((char*)&count,4)&&count>0);possible.resize(count);for(auto&g:possible)assert(in.read((char*)g.data(),g.size()));
        int s,q,index;while(in.read((char*)&s,4)){
            assert(in.read((char*)&q,4)&&s>0&&s<(1<<17)&&pop(s)==4&&pop(q)==1&&(s&q));
            if((s&-s)==q)pos[s]=rowData.size();
            assert(pos[s]+pop((q-1)&s)==int(rowData.size()));
            assert(in.read((char*)&index,4)&&index>=0&&index<count);rowData.push_back(index);
        }
        assert(in.eof()&&rowData.size()==9520);
    }
    const Relation& edges(int q,int degree,std::array<int,3> tags){
        int raw=degree*512+64*tags[0]+8*tags[1]+tags[2];auto ix=std::make_pair(q,raw);
        auto it=matrices.find(ix);if(it!=matrices.end())return it->second;
        Relation m{};for(int a=0;a<17;a++)for(int b=0;b<17;b++)if(a!=b&&(q&(1<<a|1<<b))==0){
            for(int c=0;c<17;c++)if(c!=a&&c!=b&&q!=(1<<c)){
                int s=q|(1<<a)|(1<<b)|(1<<c);std::array<std::pair<int,int>,3> ord{{{a,tags[0]},{b,tags[1]},{c,tags[2]}}};
                std::sort(ord.begin(),ord.end());int k=(degree-11)*512+64*ord[0].second+8*ord[1].second+ord[2].second;
                int z=possible[rowData[pos[s]+pop((q-1)&s)]][k];z=std::min(z,rowLimit[s]+1);m.upper[a][b][c]=z;if(z){
                    m.live[a][b]|=1u<<c;int coords[3]{a,b,c};
                    for(int h=0;h<3;h++){
                        auto& one=m.one[h][coords[h]];one=std::max<int>(one,z);
                        auto& two=m.two[h][coords[(h+1)%3]][coords[(h+2)%3]];two=std::max<int>(two,z);
                    }
                }
            }
        }
        return matrices.emplace(ix,m).first->second;
    }
    void prepare(int q,const Template& h,int u){
        constraints.clear();if(q!=forQ){matrices.clear();forQ=q;}
        for(int r:h.f)if(!(r&(1<<u))){
            std::array<int,3> tags{};auto v=verts(r);for(int j=0;j<3;j++){
                int bit=1<<v[j];for(int other:h.f){int s=other&r;tags[j]+=(s==bit)+4*(s==(r^bit));}
            }
            at[r]=constraints.size();constraints.push_back({r,v[0],v[1],v[2],&edges(q,h.d,tags)});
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
                        auto m=t.graph->live[a][std::countr_zero(bb)]&target[t.c];
                        if(m){left|=aa&-aa;mid|=bb&-bb;right|=m;}
                    }
                }
                if(!left)return false;
                changed|=target[t.a]!=int(left)||target[t.b]!=int(mid)||target[t.c]!=int(right);
                target[t.a]=left;target[t.b]=mid;target[t.c]=right;
            }
        }
        earlyTotal=0;
        for(auto t:constraints){
            int best=0;
            for(unsigned x=target[t.a];x&&best<21;x&=x-1)for(unsigned y=target[t.b];y&&best<21;y&=y-1)
                for(unsigned z=target[t.c];z&&best<21;z&=z-1){
                    int m=t.graph->upper[std::countr_zero(x)][std::countr_zero(y)][std::countr_zero(z)];
                    best=std::max(best,m);}
            if(!best)return false;early[t.row]=21-best;earlyTotal+=21-best;
        }
        return true;
    }
    struct Step{int i,before,after;};
    using Steps=std::vector<std::vector<Step>>;
    Steps steps(const std::vector<int>& labels,const std::vector<int>& order)const{
        Steps by(order.size());unsigned visited=0;for(int x:labels)visited|=1u<<x;
        for(int k=0;k<int(order.size());k++){
            int z=order[k];for(int i=0;i<int(constraints.size());i++){
                const auto& t=constraints[i];int adj[3]{t.a,t.b,t.c},old=0,now=0;
                for(int j=0;j<3;j++){if(visited>>adj[j]&1)old|=1<<j;if(adj[j]==z)now|=1<<j;}
                if(now)by[k].push_back({i,old,old|now});
            }visited|=1u<<z;
        }
        return by;
    }
    int upper(const Constraint& t,int type,const std::array<int,V>& mapping)const{
        int start=21-early[t.row];if(!type)return start;
        const auto& a=*t.graph;int label[3]{t.a,t.b,t.c};
        auto pos=[&](int j){return std::countr_zero(unsigned(mapping[label[j]]));};
        int n=0;if(type==7)n=a.upper[pos(0)][pos(1)][pos(2)];
        else if(std::popcount(unsigned(type))==1){int k=std::countr_zero(unsigned(type));n=a.one[k][pos(k)];}
        else{int k=std::countr_zero(unsigned(7^type));n=a.two[k][pos((k+1)%3)][pos((k+2)%3)];}
        return std::min(start,n);
    }
    int update(const std::vector<Step>& step,const std::array<int,V>& mapping)const{
        int delta=0;for(const auto& s:step){
            const auto& t=constraints[s.i];int a=upper(t,s.before,mapping),b=upper(t,s.after,mapping);
            if(!b)return -1;assert(a>=b);delta+=a-b;
        }return delta;
    }
    int limit(int r,const std::array<int,V>& map)const{
        auto t=constraints.at(at[r]);
        return int(t.graph->upper[std::countr_zero(unsigned(map[t.a]))][std::countr_zero(unsigned(map[t.b]))][std::countr_zero(unsigned(map[t.c]))])-1;
    }
};
