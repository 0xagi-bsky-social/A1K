// General seventeen-site reciprocal tables, using a two-vertex increment of
// the literal graph fingerprint and no degree regularity assumption.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
U mix(U x){x+=0x9e3779b97f4a7c15ull;x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;x=(x^(x>>27))*0x94d049bb133111ebull;return x^(x>>31);}
U color(int d){return d?mix(d):0;}
U edge(int i,int j){if(i>j)swap(i,j);return mix(64+16*i+j);}
struct Table {
    unordered_map<U,int> ids;vector<U> classes;
    unordered_map<unsigned,int> corner;
    std::uint16_t weights[19][256][256][7]{};
    struct Entry{uint8_t mask=0;array<U,4> graph{};};
    array<array<Entry,256>,256> cells{};long long models=0,triples=0;
    int id(U k){auto [i,fresh]=ids.emplace(k,ids.size());if(fresh)classes.push_back(k);assert(i->second<256);return i->second;}
    void add(const vector<int>& rows){
        int d=rows.size(),weight=0;vector<int> B;
        for(int r:rows){int v=3*d;for(int s:rows){int k=popcount(unsigned(r&s));v+=k==0?3:k==2?-1:0;}
            B.push_back(v);weight+=v;}
        uint8_t enc[16][16][16]{};int degree[16]{};
        for(int i=0;i<16;i++){
            int adj[16]{},deg[16]{};
            for(int r:rows)if(r&(1<<i)){
                int e=r^(1<<i),a=countr_zero(unsigned(e)),b=bit_width(unsigned(e))-1;
                adj[a]|=1<<b;adj[b]|=1<<a;++deg[a];++deg[b];++degree[i];
            }
            U base=0,first[16]{},second[16]{};
            for(int a=0;a<16;a++){
                base+=color(deg[a]);first[a]=color(deg[a]+3)-color(deg[a]);second[a]=color(deg[a]+6)-color(deg[a]);
                for(int t=adj[a];t;t&=t-1){int b=countr_zero(unsigned(t));U regular=edge(deg[a],deg[b]);
                    if(a<b)base+=regular;first[a]+=edge(deg[a]+3,deg[b])-regular;second[a]+=edge(deg[a]+6,deg[b])-regular;}
            }
            for(int a=0;a<16;a++)if(a!=i)for(int b=0;b<16;b++)if(b!=i&&b!=a){
                U k=base+first[a]+second[b];
                if(adj[a]&(1<<b))k+=edge(deg[a]+3,deg[b]+6)-edge(deg[a]+3,deg[b])-edge(deg[a],deg[b]+6)+edge(deg[a],deg[b]);
                enc[i][a][b]=id(k);
            }
        }
        for(int p=0;p<16;p++)for(int q=0;q<16;q++)if(p!=q)for(int t=0;t<16;t++)if(t!=p&&t!=q){
            int a=enc[p][q][t],b=enc[q][p][t];auto& e=cells[a][b];int third=enc[t][p][q];
            e.mask|=1u<<degree[t];e.graph[third/64]|=1ull<<(third%64);++triples;
            auto& w=weights[d][a][b][degree[t]];w=max<int>(w,weight);
        }
        for(int i=0;i<d;i++){
            array<int,3> v;int j=0;for(int r=rows[i];r;r&=r-1)v[j++]=countr_zero(unsigned(r));
            do{int p=v[0],q=v[1],t=v[2];unsigned k=(enc[p][q][t]<<16)|(enc[q][p][t]<<8)|enc[t][p][q];
                corner[k]=max(corner[k],B[i]);}while(next_permutation(v.begin(),v.end()));
        }
        ++models;
    }
    void write(int cap){
        int n=classes.size();assert(n<=128);string tag="reciprocal_"+to_string(cap);
        ofstream out(tag+".txt"),graph(tag+"_graphs.txt");out<<n<<'\n';graph<<n<<'\n';for(U x:classes)out<<x<<'\n';
        int filled=0;
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(cells[i][j].mask){auto e=cells[i][j];
            out<<i<<' '<<j<<' '<<unsigned(e.mask)<<'\n';graph<<i<<' '<<j<<' '<<e.graph[0]<<' '<<e.graph[1]<<'\n';++filled;}
        cout<<cap<<' '<<models<<' '<<triples<<' '<<n<<' '<<filled<<endl;
        ofstream corners(tag+"_corners.txt"),cost(tag+"_weights.txt");
        vector<pair<unsigned,int>> ordered(corner.begin(),corner.end());sort(ordered.begin(),ordered.end());
        for(auto [k,w]:ordered)corners<<(k>>16)<<' '<<((k>>8)&255)<<' '<<(k&255)<<' '<<w<<'\n';
        for(int d=1;d<=cap;d++)for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int g=0;g<=6;g++){
            int w=weights[d][a][b][g];if(w)cost<<d<<' '<<a<<' '<<b<<' '<<g<<' '<<w<<'\n';}
    }
};
int main(){
    ifstream in("all_links.txt");if(!in)return 2;static Table table;string line;int prior=0;
    while(getline(in,line)){
        istringstream is(line);int d,r,used=0;is>>d;
        if(prior!=d && prior>=14)table.write(prior);
        if(d>18)break;prior=d;vector<int> rows;
        while(is>>r){rows.push_back(r);used|=r;}if(used>>16)continue;
        assert(int(rows.size())==d);table.add(rows);
    }
}
