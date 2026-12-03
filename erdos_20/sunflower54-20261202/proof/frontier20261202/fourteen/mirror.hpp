// The projection of the *first-only* rows onto a row of the second degree-fourteen star
// must fit one of the literal possible exterior-cell profiles of that second row.
struct MirrorAnchor {
    using U=Anchor16::U;
    std::array<U,17*17*17> projected{};
    std::vector<unsigned char> allowed;
    struct Face{int i,j,k,tag;};
    std::array<Face,1<<17> byTriple{};
    int index(int a,int b,int c)const{return (a*17+b)*17+c;}
    void root(const std::vector<int>& K,int q){
        allowed.assign(512*17*17*17,0);
        std::array<unsigned,17> incidence{};unsigned fullMask=0;
        for(int e:K)if(!(e&q)){
            int b=1<<std::popcount(fullMask);fullMask|=b;
            for(int u:verts(e))incidence[u]|=b;
        }
        for(int a=0;a<V-1;a++)for(int b=0;b<V-1;b++)if(b!=a)
            for(int c=0;c<V-1;c++)if(c!=a&&c!=b){
                Anchor16::Cell cells;
                for(unsigned k=0;k<8;k++){
                    unsigned m=fullMask;
                    m&=k&1?incidence[a]:~incidence[a];m&=k&2?incidence[b]:~incidence[b];m&=k&4?incidence[c]:~incidence[c];
                    cells[k]=std::popcount(m);
                }
                projected[index(a,b,c)]=Anchor16::pack(cells);
            }
    }
    void prepare(const Template& h,int u){
        for(int e:h.f)if(!(e&(1<<u))){
            auto sites=verts(e);Anchor16::Trio indices{};
            for(int j=0;j<3;j++){int b=1<<sites[j];for(int f:h.f)if(e!=f)
                indices[j]+=int((f&e)==b)+4*int((f&e)==(e^b));}
            byTriple[e]={sites[0],sites[1],sites[2],Anchor16::code(indices)};
        }
    }
    bool accepts(int e,const std::array<int,V>& map,Anchor16& a){
        auto [x,y,z,tag]=byTriple[e];
        int k=index(std::countr_zero(unsigned(map[x])),std::countr_zero(unsigned(map[y])),std::countr_zero(unsigned(map[z])));
        auto& result=allowed[tag*17*17*17+k];if(result)return result==2;
        U low=projected[k];auto &memo=a.memory[tag];auto known=memo.find(low);
        bool yes;
        if(known!=memo.end())yes=known->second;
        else{yes=std::any_of(a.cells[tag].begin(),a.cells[tag].end(),[&](U cap){return Anchor16::fits(cap,low);});
             if(memo.size()<15000)memo[low]=yes;}
        result=yes?2:1;return yes;
    }
};
