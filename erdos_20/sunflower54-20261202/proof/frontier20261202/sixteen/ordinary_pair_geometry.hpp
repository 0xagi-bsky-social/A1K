// The shared pair-link at each ordinary pair must have the same codegree and
// the same marked graph from the two complete endpoint stars.
#include "coflag18.hpp"
struct GeneralReciprocal {
    Coflag catalog;
    Coflag::Encoding first{};
    std::map<const Template*,Coflag::Encoding> other;
    int pp[17][17]{},qsite;
    std::vector<bool> firstRow;
    unsigned image[17][17][17]{};
#ifdef RECIPROCAL_PRICES
    static constexpr int multipliers[4]={0,24,96,192},neg=-100000;
    using Reward=std::array<int,4>;using ByDegree=std::array<Reward,7>;
    std::vector<ByDegree> values;
    Reward absolute{},floor{};
    Reward ceilings[17][17][17][17];
    int sharedRoot[17][17]{};
    static int B(const std::vector<int>& f,int r){int score=3*f.size();for(int v:f){int h=pop(r&v);score+=h==0?3:h==2?-1:0;}return score;}
    using Physical=std::array<short,16>;
    std::vector<std::array<Physical,7>> degreeWeight;
    Physical endpoint[17][17][17][17];
    int volume=0,totalFloor=0;
    bool complete(const Template& h,int u,const std::array<int,V>& map) const {
        std::array<int,17> sites{};unsigned free=(1u<<17)-1;free^=1u<<qsite;
        for(int x=0;x<h.span;x++)if(x!=u){sites[x]=std::countr_zero(unsigned(map[x]));free^=map[x];}
        for(int x=h.span;x<17;x++){assert(free);int b=free&-free;free^=b;sites[x]=std::countr_zero(unsigned(b));}
        assert(!free);
        std::array<Physical,17> ag;
        for(auto& v:ag)v.fill(2000);
        for(int x=0;x<17;x++)if(x!=u)for(int z=0;z<x;z++)if(z!=u){
            int s=sites[x],t=sites[z];
            if(!(image[x][z][t]&(1u<<s)))return false;
            for(int d=6;d<=15;d++){
                ag[x][d]=std::min(ag[x][d],endpoint[x][z][s][t][d]);
                ag[z][d]=std::min(ag[z][d],endpoint[z][x][t][s][d]);}
        }
        // Each chosen ordinary point has one physical degree across all fifteen comparisons.
        // Its reward must therefore lie below the minimum of the corresponding pointwise bounds.
        std::array<int,241> dp,nxt;dp.fill(-50000);dp[0]=0;int count=0;
        for(int x=0;x<17;x++)if(x!=u){
            nxt.fill(-50000);
            for(int t=6*count;t<=15*count&&t<=volume;t++)if(dp[t]>=0)for(int d=6;d<=15;d++)if(ag[x][d]>=0)
                nxt[t+d]=std::max(nxt[t+d],dp[t]+ag[x][d]);
            dp=nxt;count++;
        }
        if(dp[volume]<totalFloor)return false;
        Reward total{};
        for(int x=0;x<17;x++)if(x!=u){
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
        std::string file="/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261127/single16/reciprocal18/reciprocal_"+std::to_string(upper);
        catalog.load((file+".txt").c_str());catalog.loadThirdGraphs((file+"_graphs.txt").c_str());
#ifdef RECIPROCAL_PRICES
        catalog.loadCorner((file+"_corners.txt").c_str());
        degreeWeight.resize(catalog.kinds*catalog.kinds);for(auto& v:degreeWeight)for(auto& a:v)a.fill(-1);values.resize(catalog.kinds*catalog.kinds);for(auto& e:values)for(auto& k:e)k.fill(neg);absolute.fill(neg);
        std::ifstream in(file+"_weights.txt");if(!in)throw std::runtime_error("missing reciprocal weight table");
        int d,a,b,g,w;while(in>>d>>a>>b>>g>>w){
            if(d==D)w=std::min(w,firstWeight);
            degreeWeight.at(a*catalog.kinds+b).at(g).at(d)=w;
            auto& v=values.at(a*catalog.kinds+b).at(g);
            for(int j=0;j<4;j++){int gain=w-multipliers[j]*(upper-d);v[j]=std::max(v[j],gain);absolute[j]=std::max(absolute[j],gain);}
        }
        if(!in.eof())throw std::runtime_error("invalid reciprocal weight data");
#endif
    }
    void root(const std::vector<int>& f,int q){
        qsite=q;first=catalog.encode(f,false);firstRow.assign(1<<17,false);
        for(auto& row:pp)std::fill(std::begin(row),std::end(row),0);
        for(int r:f){firstRow[r]=true;for(int a:verts(r))for(int b:verts(r))if(a!=b)pp[a][b]++;}
#ifdef RECIPROCAL_PRICES
        for(auto& r:sharedRoot)std::fill(std::begin(r),std::end(r),0);
        for(int r:f)if(r&(1<<q)){auto pts=verts(r^(1<<q));sharedRoot[pts[0]][pts[1]]=sharedRoot[pts[1]][pts[0]]=B(f,r);}
#endif
    }
    void prepare(const Template& h,int u,int N,int D,int upper,int firstWeight,int secondWeight){
        auto it=other.find(&h);if(it==other.end())it=other.emplace(&h,catalog.encode(h.f,false)).first;
        auto& enc=it->second;int qp[17][17]{};
        for(int r:h.f)for(int a:verts(r))for(int b:verts(r))if(a!=b)qp[a][b]++;
#ifdef RECIPROCAL_PRICES
        volume=4*N-D-h.d;totalFloor=requiredWeight(N,MATE_CAP)-firstWeight-secondWeight;
        int deficit=(V-2)*upper-(4*N-D-h.d),C=6*(N+1-MATE_CAP);int shared[17][17]{};Reward minimum{};
        for(int r:h.f)if(r&(1<<u)){auto pts=verts(r^(1<<u));shared[pts[0]][pts[1]]=shared[pts[1]][pts[0]]=B(h.f,r);}
        for(int j=0;j<4;j++){
            floor[j]=requiredWeight(N,MATE_CAP)-firstWeight-secondWeight-multipliers[j]*deficit;
            minimum[j]=floor[j]-(V-4)*absolute[j];
        }
#endif
        for(int x=0;x<17;x++)if(x!=u)for(int z=0;z<x;z++)if(z!=u){
            std::fill(std::begin(image[x][z]),std::end(image[x][z]),0);
            std::fill(std::begin(image[z][x]),std::end(image[z][x]),0);
            for(int s=0;s<17;s++)if(s!=qsite)for(int t=0;t<17;t++)if(t!=s&&t!=qsite){
                int a=first[s][qsite][t],b=enc[x][u][z],c=first[t][qsite][s],d=enc[z][u][x];
                int lower=pp[s][t]+qp[x][z]-firstRow[(1<<qsite)|(1<<s)|(1<<t)];
                unsigned mutual=catalog(a,b)&catalog(c,d)&(~0u<<lower);
#ifdef RECIPROCAL_PRICES
                if(sharedRoot[s][t]!=0&&shared[x][z]!=0&&!catalog.sharedRowFeasible(a,b,c,d,C-sharedRoot[s][t]-shared[x][z]))continue;
                auto& left=values[a*catalog.kinds+b];auto& right=values[c*catalog.kinds+d];
                auto& ep=endpoint[x][z][s][t];auto& eq=endpoint[z][x][t][s];ep.fill(-1);eq.fill(-1);
                Reward ltop,rtop;ltop.fill(neg);rtop.fill(neg);
                for(unsigned rem=mutual;rem;rem&=rem-1){int g=std::countr_zero(rem);bool use=true;
                    for(int j=0;j<4;j++)if(left[g][j]+right[g][j]<minimum[j])use=false;
                    if(!use){mutual&=~(1u<<g);continue;}
                    for(int k=6;k<=upper;k++){
                        ep[k]=std::max(ep[k],degreeWeight[a*catalog.kinds+b][g][k]);
                        eq[k]=std::max(eq[k],degreeWeight[c*catalog.kinds+d][g][k]);}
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
