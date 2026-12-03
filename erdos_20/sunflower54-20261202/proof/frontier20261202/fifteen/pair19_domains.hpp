// Check a simultaneous degree assignment for the first star and its fully aligned shared rows.
struct DegreeDomains {
    using Triple=array<int,3>;
    using GradeRows=array<int,16>;
    using Pair=uint64_t;
    static int word(Triple s){return s[0]*64+s[1]*8+s[2];}
    struct Relation {
        array<array<int,16>,16> cells{};unordered_map<unsigned,int> cache;
        int outcomes(int a,int b){unsigned id=(unsigned(a)<<16)|unsigned(b);
            auto it=cache.find(id);if(it!=cache.end())return it->second;
            int s=0;for(int h=a;h;h&=h-1)for(int k=b;k;k&=k-1)s|=cells[countr_zero(unsigned(h))][countr_zero(unsigned(k))];
            if(cache.size()<10000)cache.emplace(id,s);return s;}
    };
    array<Relation,512> trip;
    map<pair<int,Pair>,GradeRows> pairwise;
    unordered_map<unsigned long long,GradeRows> tagged;
    struct Face{Triple labels,ids;};
    vector<Face> faces;
    bool ready=false; int cap=stoi(getenv("SUNFLOWER_PAIR_CAP")); array<int,V> rootD{};
    static Pair key(array<int,4> counts){return counts[0]+(Pair(counts[1])<<8)+(Pair(counts[2])<<16)+(Pair(counts[3])<<24);}
    void setup(const vector<int>& root,const string& input){
        rootD.fill(0); for(int r:root)for(int a:verts(r))++rootD[a]; faces.clear();for(int e:root){Face f;Triple tags;int j=0;for(int b=e;b;b&=b-1){
            int v=b&-b;f.labels[j]=countr_zero(unsigned(v));int t=0;
            for(int s:root)if(s!=e)t+=int((s&e)==v)+4*int((s&e)==(e^v));tags[j++]=t;}
            for(int i=0;i<3;i++)f.ids[i]=word({tags[(i+1)%3],tags[(i+2)%3],tags[i]});faces.push_back(f);}
        if(ready)return;ready=true;
        ifstream file(input,ios::binary);assert(file);array<uint8_t,16> c;
        while(file.read(reinterpret_cast<char*>(c.data()),16)){
            array<int,4> d{};for(int i=0;i<4;i++)for(int m=0;m<16;m++)if(m>>i&1)d[i]+=c[m];
            bool ok=true;for(int i=0;i<4;i++){
                int h=2*c[0];for(int j=0;j<4;j++)if(j!=i)h+=c[1<<j];if(h>(d[i]<=7?59:60)||d[i]<minimumLower())ok=false;
                for(int j=0;j<i;j++){int b=(1<<i)|(1<<j),k=0;for(int m=0;m<16;m++)if((m&b)==b)k+=c[m];
                    if(d[i]+d[j]<max(19,16+k)||(d[i]==15&&d[j]==15&&k>cap))ok=false;}}
            if(!ok)continue;
            array<int,4> z{0,1,2,3};do{int p=z[3];if(d[p]!=15)continue;int q=z[0],a=z[1],b=z[2];Triple t;
                for(int j=0;j<3;j++){int u=z[j];t[j]=c[(1<<p)|(1<<u)]+4*c[15^(1<<u)];}
                trip[word(t)].cells[d[q]][d[a]]|=1<<d[b];
                int Q=1<<q,A=1<<a,B=1<<b;
                auto code=key({c[Q],c[Q|A],c[Q|B],c[Q|A|B]});
                pairwise[{word(t),code}][d[a]]|=1<<d[b];
            }while(next_permutation(z.begin(),z.end()));
        }
        ifstream marks("roles_two_marks"+to_string(V)+".txt");assert(marks);int mode,d,w,vp,vq;unsigned long long k;
        while(marks>>mode>>k>>d>>w>>vp>>vq)if(mode==1&&d>=minimumLower()&&d<=15){
            auto& a=tagged[k];a[d]=max(a[d],w);}
    }
    array<int,V> allowed{};
    bool check(const Template& H,int u,const array<int,V>& mapping,int q,const Anchor16& anchor,
               const array<ThirdStars::Slice,V>& first,const array<ThirdStars::Slice,V>& second,
               const array<int,V>& firstCommon,const array<int,V>& nextCommon,int rootWeight,int donorWeight){
        struct Edge{int a,b;const GradeRows* relation;};vector<Edge> rows;
        for(int f:H.f)if(f&(1<<u)){
            int moved=0;for(int x:verts(f^(1<<u)))moved|=mapping[x];const auto& r=anchor.root.at(anchor.byMask[moved|q]);
            int s=-1,t=-1;for(int x:verts(f^(1<<u))){if(mapping[x]==1<<r.sites[1])s=x;if(mapping[x]==1<<r.sites[2])t=x;}
            assert(s>=0&&t>=0);array<int,4> counts{};for(int g:H.f)if(!(g&(1<<u)))++counts[(g>>s&1)+2*(g>>t&1)];
            auto it=pairwise.find({r.tag,key(counts)});if(it==pairwise.end())return false;
            rows.push_back({r.sites[1],r.sites[2],&it->second});
        }
        int p=V-1,atQ=countr_zero(unsigned(q)),common=0;array<int,V> source;source.fill(-1);
        for(int f:H.f)if(f&(1<<u))for(int x:verts(f^(1<<u))){int y=countr_zero(unsigned(mapping[x]));source[y]=x;common|=1<<x;}
        array<GradeRows,V> maxWeights; array<int,V> donorD{};for(int row:H.f)for(int a:verts(row))++donorD[a];
        for(int y=0;y<V-1;y++)if(y!=atQ){
            auto& maxW=maxWeights[y];maxW.fill(0);auto add=[&](const ThirdStars::Slice& s,int mark,int otherCodegree){
                auto id=ThirdStars::partial(first[y],s,firstCommon[y],mark);auto it=tagged.find(id);
                if(it==tagged.end())return;for(int d=minimumLower();d<=15;d++)if(d!=15||otherCodegree<=cap)maxW[d]=max(maxW[d],it->second[d]);};
            if(source[y]>=0)add(second[source[y]],nextCommon[source[y]],donorD[source[y]]);
            else{if(H.span<V-1){ThirdStars::Slice empty;add(empty,0,0);}
                for(int x=0;x<H.span;x++)if(x!=u&&!(common>>x&1))add(second[x],nextCommon[x],donorD[x]);}
            if(rootD[y]>cap)maxW[15]=0; allowed[y]=0;for(int d=minimumLower();d<=15;d++)if(maxW[d])allowed[y]|=1<<d;if(!allowed[y])return false;
            
        }
        allowed[p]=1<<15;allowed[atQ]=1<<H.d;
        bool change=true;while(change){change=false;
            for(auto e:rows){int A=0,B=0;for(int v=allowed[e.a];v;v&=v-1){int d=countr_zero(unsigned(v)),b=(*e.relation)[d]&allowed[e.b];
                if(b){A|=1<<d;B|=b;}}if(!A||!B)return false;if(A!=allowed[e.a]||B!=allowed[e.b]){allowed[e.a]=A;allowed[e.b]=B;change=true;}}
            for(auto f:faces)for(int j=0;j<3;j++){int u0=f.labels[j],n=allowed[u0]&trip[f.ids[j]].outcomes(allowed[f.labels[(j+1)%3]],allowed[f.labels[(j+2)%3]]);
                if(!n)return false;if(n!=allowed[u0]){allowed[u0]=n;change=true;}}
            int lo=0,hi=0;for(int k:allowed){lo+=countr_zero(unsigned(k));hi+=bit_width(unsigned(k))-1;}
            if(lo>220||hi<220)return false;
            for(int y=0;y<V-1;y++)if(y!=atQ){int dm=countr_zero(unsigned(allowed[y])),dd=bit_width(unsigned(allowed[y]))-1,cut=0;
                for(int b=allowed[y];b;b&=b-1){int d=countr_zero(unsigned(b));if(lo-dm+d>220||hi-dd+d<220)cut|=b&-b;}
                if(cut){allowed[y]^=cut;if(!allowed[y])return false;change=true;}}
        }
        constexpr int bad=-100000;array<array<int,56>,5> dp,next;
        for(auto& r:dp)r.fill(bad);dp[0][0]=rootWeight+donorWeight;
        int loss=15*(V-1)+H.d-220;
        for(int y=0;y<V-1;y++)if(y!=atQ){for(auto& r:next)r.fill(bad);
            for(int m=allowed[y];m;m&=m-1){int d=countr_zero(unsigned(m)),inc=(d==15);
                for(int h=0;h+inc<5;h++)for(int j=0;j+15-d<=loss;j++)if(dp[h][j]!=bad)
                    next[h+inc][j+15-d]=max(next[h+inc][j+15-d],dp[h][j]+maxWeights[y][d]);
            }dp=next;}
        for(int h=0;h<=(cap==1?1:2);h++)if(dp[h][loss]>=12216)return true;return false;
    }
};
