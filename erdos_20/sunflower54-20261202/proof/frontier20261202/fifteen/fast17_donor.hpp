// Reduce the next-star cases by bounding the entire board if none of the retained cases occurs.
struct DonorSelection {
    using Index=std::tuple<int,int,int>; // first-link orbit, partner degree, partner weight
    using Score=std::array<int,5>;
    struct Case {int d,w,b;long double cost;};
    std::set<Index> required;
    static constexpr int neg=-10000000;
    static constexpr int a[5]={1,0,1,1,4},b[5]={0,1,4,16,1};
    static int graphKind(const std::vector<int>& f,int v){
        int adj[V]={},used=0;
        for(int r:f)if(r>>v&1){
            unsigned e=r^(1<<v);
            int x=std::countr_zero(e),y=std::bit_width(e)-1;adj[x]|=1<<y;adj[y]|=1<<x;used|=e;
        }
        std::vector<int> comps;
        while(used){
            int q=used&-used,found=0,sum=0;
            while(q){
                int bit=q&-q,k=std::countr_zero(unsigned(bit));q^=bit;
                found|=bit;sum+=pop(adj[k]);q|=adj[k]&~found;
            }
            used&=~found;comps.push_back(8*pop(found)+sum/2);
        }
        std::sort(comps.begin(),comps.end());int code=0;for(int x:comps)code=code*64+x;return code;
    }
    static int weight(const Template& t){
        int w=3*t.d*t.d;for(int i=0;i<t.d;i++)for(int j=0;j<i;j++){
            int k=pop(t.f[i]&t.f[j]);if(!k)w+=6;if(k==2)w-=2;
        }
        return w;
    }
    static int contribution(const Template& t,int u){
        int total=0;for(int row:t.f)if(row>>u&1){
            int s=0,k=0;for(int other:t.f){int h=pop(other&row);s+=h==0;k+=h==2;}
            total+=3*(t.d+s)-k;
        }
        return total;
    }
    using Bounds=std::array<std::array<Score,21>,V>;
    static void add(Bounds& dst,int orbit,int d,int w,int v){
        for(int k=0;k<5;k++)dst[orbit][d][k]=std::max(dst[orbit][d][k],a[k]*w+b[k]*v);
    }
    void select(const Template& root,int N,int U,int mate,int partner,const std::vector<int>& marked,const vector<vector<unsigned>>& permitted){
        int D=root.d,W=weight(root),deficit=D+(V-1)*U-4*N;
        std::set<int> mark(marked.begin(),marked.end());
        Bounds fallback;for(auto& i:fallback)for(auto& d:i)d.fill(neg);
        std::array<int,V> kind{};for(int i:root.roles)kind[i]=graphKind(root.f,i);
        std::ifstream in("role_score_low.txt");if(!in)throw std::runtime_error("missing low-degree complete-link roles");
        int d,span,g,w,v;
        while(in>>d>>span>>g>>w>>v)if(span<V && d<=U && d<lowestPartner)for(int i:root.roles)if(kind[i]==g)add(fallback,i,d,w,v);
        // Degree-wise maxima, including templates of a site not meeting p.
        constexpr int absolute[]={0,3,18,39,72,111,162,219,288,359,442,533,636,741,858,981,1116,1257,1410,1569,1740};
        for(int j=1;j<=U;j++)add(fallback,V-1,j,j==D?std::min(W,absolute[j]):absolute[j],0);
        std::map<Index,Case> cases;
        for(const auto& t:all)if(t.span<V&&t.d>=lowestPartner&&t.d<U){
            int w2=weight(t);if(t.d==D&&w2>W)continue;
            for(int u:t.roles){
                int k=graphKind(t.f,u),b2=contribution(t,u),vertices=0;
                for(int r:t.f)if(r>>u&1)vertices|=r^(1<<u);
                long double cost=1;int anchor=pop(vertices);
                for(int m=0;m<t.span-1-anchor;m++)cost*=V-2-anchor-m;
                for(int i:root.roles)if(kind[i]==k&&(permitted[i][&t-all.data()]>>u&1)){
                    if(!mark.count(i)||t.d<partner){add(fallback,i,t.d,w2,b2);continue;}
                    Index tag{i,t.d,w2};auto& c=cases[tag];c.d=t.d;c.w=w2;c.b=std::max(c.b,b2);c.cost+=cost;
                }
            }
        }
        std::vector<int> sites=root.orbit;
        sites.resize(V-1,V-1);
        int global=requiredWeight(N,mate)-W;
        int centered=6*(N+1-mate)*D-W;
        auto impossible=[&](const Bounds& op){
            for(int k=0;k<5;k++){
                std::array<std::vector<int>,4> dp, next;
                for(int f=0;f<4;f++){dp[f].assign(deficit+1,neg);next[f].assign(deficit+1,neg);}
                dp[0][0]=0;
                for(int i:sites){
                    for(auto& v:next)std::fill(v.begin(),v.end(),neg);
                    for(int j=minimumLower();j<=U;j++){
                        int loss=U-j,value=op[i][j][k];if(value==neg)continue;
                        for(int flag=0;flag<4;flag++)for(int r=0; r+loss<=deficit;r++)if(dp[flag][r]!=neg){
                            int f=flag | int(j<=minimumUpper()) | ((mark.count(i)&&j>=partner)?2:0);
                            next[f][r+loss]=std::max(next[f][r+loss],dp[flag][r]+value);
                        }
                    }
                    dp.swap(next);
                }
                if(dp[3][deficit]<a[k]*global+b[k]*centered)return true;
            }
            return false;
        };
        if(!impossible(fallback))throw std::logic_error("incomplete initial donor cover");
        std::vector<Index> order;for(auto& [tag,c]:cases)order.push_back(tag);
        std::sort(order.begin(),order.end(),[&](const Index& x,const Index& y){return cases[x].cost>cases[y].cost;});
        for(auto tag:order){
            auto [i,d,w]=tag;auto prior=fallback[i][d];
            add(fallback,i,d,w,cases[tag].b);
            if(!impossible(fallback)){required.insert(tag);fallback[i][d]=prior;}
        }
        if(!impossible(fallback))throw std::logic_error("remaining donor types meet both budgets");
    }
};
