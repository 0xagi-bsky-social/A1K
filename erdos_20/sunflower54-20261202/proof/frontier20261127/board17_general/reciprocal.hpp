// The shared pair-link at each ordinary pair must have the same codegree and
// the same marked graph from the two complete endpoint stars.
#include "../regular17/coflag.hpp"
struct GeneralReciprocal {
    Coflag catalog;
    Coflag::Encoding first{};
    std::map<const Template*,Coflag::Encoding> other;
    int pp[16][16]{},qsite;
    std::vector<bool> firstRow;
    unsigned image[16][16][16]{};
#ifdef RECIPROCAL_PRICES
    static constexpr int multipliers[4]={0,24,96,192},neg=-100000;
    using Reward=std::array<int,4>;using ByDegree=std::array<Reward,7>;
    std::vector<ByDegree> values;
    Reward absolute{},floor{};
    Reward ceilings[16][16][16][16];
    int sharedRoot[16][16]{};
    static int B(const std::vector<int>& f,int r){int score=3*f.size();for(int v:f){int h=pop(r&v);score+=h==0?3:h==2?-1:0;}return score;}
    bool complete(const Template& h,int u,const std::array<int,V>& map) const {
        Reward total{};
        for(int x=0;x<16;x++)if(x!=u){
            Reward best=absolute;
            if(x<h.span){
                int s=std::countr_zero(unsigned(map[x]));
                for(int z=0;z<h.span;z++)if(z!=u&&z!=x){
                    int t=std::countr_zero(unsigned(map[z]));
                    for(int j=0;j<4;j++)best[j]=std::min(best[j],ceilings[x][z][s][t][j]);
                }
            }
            for(int j=0;j<4;j++)total[j]+=best[j];
        }
        for(int j=0;j<4;j++)if(total[j]<floor[j])return false;
        return true;
    }
#endif
    void load(int upper,int D,int firstWeight){
        std::string file="reciprocal_"+std::to_string(upper);
        catalog.load((file+".txt").c_str());catalog.loadThirdGraphs((file+"_graphs.txt").c_str());
#ifdef RECIPROCAL_PRICES
        file="extended_tables/"+file;catalog.loadCorner((file+"_corners.txt").c_str());
        values.resize(catalog.kinds*catalog.kinds);for(auto& e:values)for(auto& k:e)k.fill(neg);absolute.fill(neg);
        std::ifstream in(file+"_weights.txt");if(!in)throw std::runtime_error("missing reciprocal weight table");
        int d,a,b,g,w;while(in>>d>>a>>b>>g>>w){
            if(d==D)w=std::min(w,firstWeight);
            auto& v=values.at(a*catalog.kinds+b).at(g);
            for(int j=0;j<4;j++){int gain=w-multipliers[j]*(upper-d);v[j]=std::max(v[j],gain);absolute[j]=std::max(absolute[j],gain);}
        }
        if(!in.eof())throw std::runtime_error("invalid reciprocal weight data");
#endif
    }
    void root(const std::vector<int>& f,int q){
        qsite=q;first=catalog.encode(f,false);firstRow.assign(1<<16,false);
        for(auto& row:pp)std::fill(std::begin(row),std::end(row),0);
        for(int r:f){firstRow[r]=true;for(int a:verts(r))for(int b:verts(r))if(a!=b)pp[a][b]++;}
#ifdef RECIPROCAL_PRICES
        for(auto& r:sharedRoot)std::fill(std::begin(r),std::end(r),0);
        for(int r:f)if(r&(1<<q)){auto pts=verts(r^(1<<q));sharedRoot[pts[0]][pts[1]]=sharedRoot[pts[1]][pts[0]]=B(f,r);}
#endif
    }
    void prepare(const Template& h,int u,int N,int D,int upper,int firstWeight,int secondWeight){
        auto it=other.find(&h);if(it==other.end())it=other.emplace(&h,catalog.encode(h.f,false)).first;
        auto& enc=it->second;int qp[16][16]{};
        for(int r:h.f)for(int a:verts(r))for(int b:verts(r))if(a!=b)qp[a][b]++;
#ifdef RECIPROCAL_PRICES
        int deficit=(V-2)*upper-(4*N-D-h.d),C=6*(N+1-MATE_CAP);int shared[16][16]{};Reward minimum{};
        for(int r:h.f)if(r&(1<<u)){auto pts=verts(r^(1<<u));shared[pts[0]][pts[1]]=shared[pts[1]][pts[0]]=B(h.f,r);}
        for(int j=0;j<4;j++){
            floor[j]=requiredWeight(N,MATE_CAP)-firstWeight-secondWeight-multipliers[j]*deficit;
            minimum[j]=floor[j]-(V-4)*absolute[j];
        }
#endif
        for(int x=0;x<h.span;x++)if(x!=u)for(int z=0;z<x;z++)if(z!=u){
            std::fill(std::begin(image[x][z]),std::end(image[x][z]),0);
            std::fill(std::begin(image[z][x]),std::end(image[z][x]),0);
            for(int s=0;s<16;s++)if(s!=qsite)for(int t=0;t<16;t++)if(t!=s&&t!=qsite){
                int a=first[s][qsite][t],b=enc[x][u][z],c=first[t][qsite][s],d=enc[z][u][x];
                int lower=pp[s][t]+qp[x][z]-firstRow[(1<<qsite)|(1<<s)|(1<<t)];
                unsigned mutual=catalog(a,b)&catalog(c,d)&(~0u<<lower);
#ifdef RECIPROCAL_PRICES
                if(sharedRoot[s][t]!=0&&shared[x][z]!=0&&!catalog.sharedRowFeasible(a,b,c,d,C-sharedRoot[s][t]-shared[x][z]))continue;
                auto& left=values[a*catalog.kinds+b];auto& right=values[c*catalog.kinds+d];
                Reward ltop,rtop;ltop.fill(neg);rtop.fill(neg);
                for(unsigned rem=mutual;rem;rem&=rem-1){int g=std::countr_zero(rem);bool use=true;
                    for(int j=0;j<4;j++)if(left[g][j]+right[g][j]<minimum[j])use=false;
                    if(!use){mutual&=~(1u<<g);continue;}
                    for(int j=0;j<4;j++){ltop[j]=std::max(ltop[j],left[g][j]);rtop[j]=std::max(rtop[j],right[g][j]);}
                }
                ceilings[x][z][s][t]=ltop;ceilings[z][x][t][s]=rtop;
#endif
                if(mutual&&catalog.graphAgrees(a,b,c,d)){
                    image[x][z][t]|=1u<<s;image[z][x][s]|=1u<<t;
                }
            }
        }
    }
    bool anchors(const std::vector<int>& labels,const std::array<int,V>& map) const {
        for(int x:labels)for(int z:labels)if(z<x && !(image[x][z][std::countr_zero(unsigned(map[z]))]&map[x]))return false;
        return true;
    }
    int restrict(int possible,int x,const std::vector<int>& labels,const std::vector<int>& order,int depth,const std::array<int,V>& map) const {
        for(int z:labels)possible&=image[x][z][std::countr_zero(unsigned(map[z]))];
        for(int j=0;j<depth;j++){int z=order[j];possible&=image[x][z][std::countr_zero(unsigned(map[z]))];}
        return possible;
    }
};
