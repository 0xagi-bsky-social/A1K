// Full cells at the unique degree-sixteen root, conditional on the exact donor star.
struct Anchor16 {
    using Cell=array<int,8>;using Trio=array<int,3>;using U=uint64_t;
    array<vector<U>,512> cells;array<unordered_set<U>,512> shared;
    struct Row {int triple,tag;Trio sites;};vector<Row> root;
    array<int,1<<17> byMask{};bool loaded=false;
    static U pack(const Cell& v){U out=0;for(int j=0;j<8;j++)out|=U(v[j])<<(8*j);return out;}
    static bool fits(U upper,U lower){constexpr U high=0x8080808080808080ull;return (((upper|high)-lower)&high)==high;}
    static int code(const Trio& v){return 64*v[0]+8*v[1]+v[2];}
    static U four(const Cell& c){return c[1]+(U(c[3])<<8)+(U(c[5])<<16)+(U(c[7])<<24);}
    void setup(const string& file,const vector<int>& K,int q){
        if(!loaded){ifstream f(file);Trio a;Cell c;while(f>>a[0]>>a[1]>>a[2]){for(int &x:c)f>>x;int id=code(a);cells[id].push_back(pack(c));shared[id].insert(four(c));}assert(f.eof());loaded=true;}
        root.clear();for(int t:K){auto vs=verts(t);Trio v{vs[0],vs[1],vs[2]};if(t&q){int u=countr_zero(unsigned(q));swap(v[0],*find(v.begin(),v.end(),u));}
            Trio tag{};for(int j=0;j<3;j++){int b=1<<v[j];for(int e:K)if(e!=t)tag[j]+=((e&t)==b)+4*((e&t)==(t^b));}
            byMask[t]=root.size();root.push_back({t,code(tag),v});
        }
    }
    bool anchor(const Template& H,int u,const array<int,V>& m,int q){
        for(int f:H.f)if(f&(1<<u)){
            int pair=0;for(int x:verts(f^(1<<u)))pair|=m[x];const auto& R=root.at(byMask[pair|q]);
            assert(R.triple==(pair|q));unsigned a=1u<<R.sites[1],b=1u<<R.sites[2];Cell c{};
            int s=-1,t=-1;for(int x:verts(f^(1<<u))){if(unsigned(m[x])==a)s=x;if(unsigned(m[x])==b)t=x;}assert(s>=0&&t>=0);
            for(int g:H.f)if(!(g&(1<<u)))c[1+2*((g>>s)&1)+4*((g>>t)&1)]++;
            if(!shared[R.tag].count(four(c)))return false;
        }return true;
    }
    unordered_map<U,bool> memory[512];
    bool full(const vector<int>& fixed,int D){
        for(auto& r:root){Cell c{};for(int j=D;j<int(fixed.size());j++){int x=fixed[j];c[((x>>r.sites[0])&1)+2*((x>>r.sites[1])&1)+4*((x>>r.sites[2])&1)]++;}
            U low=pack(c);auto& mem=memory[r.tag];auto it=mem.find(low);
            if(it!=mem.end()){if(!it->second)return false;continue;}
            bool yes=any_of(cells[r.tag].begin(),cells[r.tag].end(),[&](U x){return fits(x,low);});if(mem.size()<15000)mem[low]=yes;if(!yes)return false;
        }return true;
    }
};
