// A common row p,q,x,y exposes the four counts of q-rows missing p
// in the four containment classes of x and y.
struct RootFrames {
    using K=std::array<int,8>;std::array<std::set<K>,17> accepted;
    std::set<std::tuple<int,int,int>> donor;
    void load(){
        const char* name=getenv("SUNFLOWER_ROOT_FRAMES");assert(name);std::ifstream in(name);assert(in);
        int v,d,w,n;while(in>>v>>d>>w>>n){
            assert(v>=0&&v<17&&d>=11&&d<=15&&n>=1&&n<=6);
            K k{};k[0]=d;k[1]=w;for(int j=0;j<n;j++){in>>k[j+2];k[j+2]++;}
            assert(accepted[v].insert(k).second);donor.emplace(v,d,w);
        }
        assert(in.eof());
    }
    bool allows(int q,const std::vector<int>& root,const Template& h,int u,
                const std::array<int,V>& mapping,int w) const {
        std::vector<std::pair<int,int>> labels;int v=std::countr_zero(unsigned(q));
        for(int t:h.f)if(t>>u&1){
            auto z=verts(t^(1<<u));assert(z.size()==2);int x=z[0],y=z[1];
            if(mapping[x]>mapping[y])std::swap(x,y);
            int pRow=q|mapping[x]|mapping[y];
            std::array<int,4> count{};for(int r:h.f)if(!(r>>u&1))++count[((r>>x)&1)+2*((r>>y)&1)];
            int word=0;for(int n:count)word=32*word+n;
            labels.emplace_back(pRow,word+1);
        }
        std::sort(labels.begin(),labels.end());assert(labels.size()<=6);
        K k{};k[0]=h.d;k[1]=w;for(int j=0;j<int(labels.size());j++)k[j+2]=labels[j].second;
        return accepted[v].count(k);
    }
};
