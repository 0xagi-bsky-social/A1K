// Root-specific upper bounds for every trace fiber of an outside row,
// followed by a literal lookup in the complete sixteen-cell row census.
#define main mate_search_main
#include "mate_caps.cpp"
#undef main
using V=vector<int>;
using Box=array<unsigned char,16>;
struct State{Box lo{},hi{};};
int main(int argc,char**argv){
    assert(argc==6);ifstream cells(argv[1],ios::binary),group(argv[2]),old(argv[3]),orb(argv[4],ios::binary);ofstream out(argv[5]);assert(cells&&group&&old&&orb&&out);
    V K(16);for(int&r:K)group>>r;
    int n,C,pv,pe,w;orb.read(reinterpret_cast<char*>(&n),4);orb.read(reinterpret_cast<char*>(&C),4);orb.read(reinterpret_cast<char*>(&pv),4);
    orb.read(reinterpret_cast<char*>(&pe),4);orb.read(reinterpret_cast<char*>(&w),4);orb.seekg(4*(pv+pe),ios::cur);
    V o(n);orb.read(reinterpret_cast<char*>(o.data()),4*n);V S(n),U(n),k0(n);for(int j=0;j<n;j++)old>>S[j]>>k0[j]>>U[j];
    array<V,21> counts;array<vector<Box>,21> row;Box maxCell{};
    Box z{};while(cells.read((char*)z.data(),16)){
        bool allowed=true;array<int,4>d{};for(int b=0;b<16;b++)for(int x=0;x<4;x++)if(b&(1<<x))d[x]+=z[b];
        for(int x=0;x<4;x++){
            if(d[x]<6||d[x]>15)allowed=false;
            int total=2*z[0];for(int y=0;y<4;y++)if(y!=x)total+=z[1<<y];if(total>60||(d[x]<=7&&total>59))allowed=false;
            for(int y=0;y<x;y++){int common=0;for(int b=0;b<16;b++)if((b&(1<<x))&&(b&(1<<y)))common+=z[b];
                if(d[x]+d[y]<max(19,16+common))allowed=false;}
        }
        if(!allowed)continue;
        row[z[0]].push_back(z);for(int b=0;b<16;b++)for(int a=0;a<16;a++)if(popcount(unsigned(a))==popcount(unsigned(b)))maxCell[a]=max(maxCell[a],z[b]);
    }
    vector<V> perm;array<int,4>per{0,1,2,3};do{
        V p(16);for(int b=0;b<16;b++)for(int a=0;a<4;a++)if(b&(1<<a))p[b]|=1<<per[a];perm.push_back(p);
    }while(next_permutation(per.begin(),per.end()));
    vector<vector<unsigned char>> legal(n,vector<unsigned char>(n,0));
    for(int j=0;j<n;++j)for(int t=0;t<j;t++)if(none_of(K.begin(),K.end(),[&](int r){return sunflower(r,S[j],S[t]);}))legal[j][t]=legal[t][j]=1;
    int G=*max_element(o.begin(),o.end())+1;V answer(G,-2),oldgroup(G,0);for(int j=0;j<n;j++)oldgroup[o[j]]=max(oldgroup[o[j]],U[j]);
    long long reduced=0,missing=0,calls=0,boxed=0;
    for(int j=0;j<n;j++)if(answer[o[j]]==-2){
        int s=S[j];V vs;for(int a=s;a;a&=a-1)vs.push_back(countr_zero(unsigned(a)));
        auto tag=[&](int t){int b=0;for(int x=0;x<4;x++)b|=((t>>vs[x])&1)<<x;return b;};
        State B;for(int r:K)B.lo[tag(r)]++;B.lo[15]++;B.hi=B.lo;B.hi[0]=oldgroup[o[j]];
        for(int b=1;b<15;b++){
            V candidates;for(int l=0;l<n;l++)if(legal[j][l]&&tag(S[l])==b)candidates.push_back(l);
            int nc=candidates.size();int cap=min(nc+int(B.lo[b]),int(maxCell[b]));
            Run h;h.ok.assign(nc,V(nc));V colors(nc),pool(nc),fixed;iota(pool.begin(),pool.end(),0);
            for(int v:candidates)h.rows.push_back(S[v]);
            for(int a=0;a<nc;a++)for(int x=0;x<a;x++)if(legal[candidates[a]][candidates[x]]&&!sunflower(s,h.rows[a],h.rows[x])){
                h.ok[a][x]=h.ok[x][a]=1;colors[a]++;colors[x]++;}
            sort(pool.begin(),pool.end(),[&](int a,int x){return colors[a]>colors[x];});
            while(cap>B.lo[b]){h.budget=100;if(h.search(pool,fixed,cap-B.lo[b]))break;--cap;}
            B.hi[b]=cap;boxed+=cap<int(maxCell[b]);
        }
        int result=-1;
        for(int g=B.hi[0];g>=B.lo[0]&&result<0;g--){
            for(auto const&p:perm){
                V order;for(int b=1;b<15;b++)if(B.lo[b]>0 || B.hi[b]<maxCell[b])order.push_back(b);
                sort(order.begin(),order.end(),[&](int a,int b){return maxCell[a]-B.hi[a]+B.lo[a]>maxCell[b]-B.hi[b]+B.lo[b];});
                for(auto const&z:row[g]){
                    ++calls;bool ok=true;for(int b:order)if(z[p[b]]<B.lo[b]||z[p[b]]>B.hi[b]){ok=false;break;}
                    if(ok){result=g;break;}
                }
                if(result>=0)break;
            }
        }
        answer[o[j]]=result;
    }
    for(int j=0;j<n;j++){int g=min(U[j],answer[o[j]]);out<<S[j]<<' '<<k0[j]<<' '<<g<<'\n';reduced+=g<U[j];missing+=g<0;}
    cout<<"census orb "<<G<<" g tightened "<<reduced<<" impossible rows "<<missing<<" nontrivial fiber bounds "<<boxed<<" sweep calls "<<calls<<endl;
}
