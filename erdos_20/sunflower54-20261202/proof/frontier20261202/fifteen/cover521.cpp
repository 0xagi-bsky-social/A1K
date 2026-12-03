// Discrete degree propagation and separable charge certificates for compulsory marked sets.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <unordered_map>
#include <vector>
using namespace std;
using T=array<int,3>;
using Domain=array<int,17>;
struct Face{T site,kind;};
int code(T s){return 64*s[0]+8*s[1]+s[2];}
struct Table {int pos[10][10]{}; unordered_map<int,int> memo;
    int image(int a,int b){auto id=a|(b<<10);if(auto it=memo.find(id);it!=memo.end())return it->second;
        int v=0;for(int x=a;x;x&=x-1)for(int y=b;y;y&=y-1)v|=pos[countr_zero(unsigned(x))][countr_zero(unsigned(y))];memo[id]=v;return v;}
};
struct Role{int d,w,v,g;};
int weight(vector<int> const& k){int w=3*k.size()*k.size();for(int x:k)for(int y:k)w+=3*int(!(x&y))-int(popcount(unsigned(x&y))==2);return w;}
int graph(vector<int> const& k,int z){
    vector<int> edges;for(int row:k)if(row>>z&1)edges.push_back(row^(1<<z));
    vector<int> digits;while(!edges.empty()){
        int support=edges.back(),count=0;bool again=true;
        while(again){again=false;for(int j=int(edges.size())-1;j>=0;j--)if(support&edges[j]){
            support|=edges[j];count++;edges.erase(edges.begin()+j);again=true;}}
        digits.push_back(8*popcount(unsigned(support))+count);
    }sort(digits.begin(),digits.end());int key=0;for(int v:digits)key=64*key+v;return key;
}
int main(int argc,char**argv){assert(argc==5);int V=stoi(argv[1]),minD=9;ifstream cells(argv[2],ios::binary),cat(argv[3]);ofstream out(argv[4]);
    assert(cells&&cat&&out);array<Table,512> rules;array<uint8_t,16> c;
    while(cells.read(reinterpret_cast<char*>(c.data()),16)){
        array<int,4> d{};for(int i=0;i<4;i++)for(int m=0;m<16;m++)if(m>>i&1)d[i]+=c[m];
        bool ok=true;for(int i=0;i<4;i++){int h=2*c[0];for(int j=0;j<4;j++)if(j!=i)h+=c[1<<j];if(h>(d[i]<=7?59:60)||d[i]<minD)ok=false;
            for(int j=0;j<i;j++){int both=(1<<i)|(1<<j),k=0;for(int m=0;m<16;m++)if((m&both)==both)k+=c[m];if(d[i]+d[j]<max(19,16+k))ok=false;}}
        if(!ok||c[0]>19||count(d.begin(),d.end(),15)>1)continue;
        array<int,4> perm{0,1,2,3};do{
            int p=perm[3];if(d[p]!=15)continue;T t{},h{};
            for(int j=0;j<3;j++){int v=perm[j];t[j]=c[(1<<p)|(1<<v)]+4*c[15^(1<<v)];h[j]=d[v]-6;}
            rules[code(t)].pos[h[0]][h[1]]|=1<<h[2];
        }while(next_permutation(perm.begin(),perm.end()));
    }
    vector<vector<int>> roots;set<array<int,4>> raw;array<int,16> ids{};set<int> good7{78,84,462,469,515,519,747,798,818,824,1018,2347};
    for(string line;getline(cat,line);){istringstream in(line);int d;in>>d;if(d<minD||d>15)continue;
        int id=ids[d]++;vector<int> k;int supp=0;for(int x;in>>x;){k.push_back(x);supp|=x;}if(d==15)roots.push_back(k);
        if(d==6&&id!=231||d==7&&!good7.count(id)||int(bit_width(unsigned(supp)))>=V)continue;
        int w=weight(k);for(int z=0;z<V-1;z++){
            int v=0;for(int a:k)if(a>>z&1){v+=3*d;for(int b:k)v+=3*int(!(a&b))-int(popcount(unsigned(a&b))==2);}
            raw.insert({d,w,v,graph(k,z)});
        }
    }assert(roots.size()==67);
    using B=array<int,4>;constexpr B a{1,0,1,1},b{0,1,1,4};constexpr int bad=-999999;
    for(int root=0;root<int(roots.size());root++){
        auto& k=roots[root];int w0=weight(k),support=0;for(int r:k)support|=r;
        array<int,17> gs{},mult{};array<array<B,10>,17> val;
        for(int i=0;i<V-1;i++){gs[i]=graph(k,i);for(auto& m:val[i])m.fill(bad);}
        for(auto [d,w,v,g]:raw)if(d<15||w<=w0)for(int i=0;i<V-1;i++)if(gs[i]==g)for(int j=0;j<4;j++)
            val[i][d-6][j]=max(val[i][d-6][j],a[j]*w+b[j]*v);
        vector<Face> faces;
        for(int row:k){Face f;T t;int i=0;for(int m=row;m;m&=m-1){int v=m&-m;f.site[i]=countr_zero(unsigned(v));++mult[f.site[i]];
            int s=0;for(int r:k)if(r!=row)s+=int((r&row)==v)+4*int((r&row)==(row^v));t[i++]=s;}
            for(i=0;i<3;i++)f.kind[i]=code({t[(i+1)%3],t[(i+2)%3],t[i]});faces.push_back(f);
        }
        Domain initial{};for(int i=0;i<V-1;i++)for(int h=0;h<10;h++)if(val[i][h][0]>bad)initial[i]|=1<<h;
        auto impossible=[&](int e,int m){
            Domain dom=initial;for(int j=0;j<V-1;j++)if(mult[j])dom[j]&=~(1<<9);for(int i=0;i<V-1;i++)if(m>>i&1)dom[i]&=(1<<(e-6))-1;
            if(any_of(dom.begin(),dom.begin()+V-1,[](int x){return !x;}))return true;
            bool changed=true;while(changed){changed=false;
                for(auto const& f:faces)for(int j=0;j<3;j++){int at=f.site[j],v=dom[at]&rules[f.kind[j]].image(dom[f.site[(j+1)%3]],dom[f.site[(j+2)%3]]);
                    if(!v)return true;if(v!=dom[at]){dom[at]=v;changed=true;}}
                int low=15,high=15;for(int i=0;i<V-1;i++){low+=6+countr_zero(unsigned(dom[i]));high+=5+bit_width(unsigned(dom[i]));}
                if(low>220||high<220)return true;
                for(int i=0;i<V-1;i++){int min=6+countr_zero(unsigned(dom[i])),max=5+bit_width(unsigned(dom[i])),cut=0;
                    for(int v=dom[i];v;v&=v-1){int d=6+countr_zero(unsigned(v));if(low-min+d>220||high-max+d<220)cut|=v&-v;}
                    if(cut){dom[i]^=cut;if(!dom[i])return true;changed=true;}}
            }
            constexpr int needW=12228,needRole=6*(56-19)*15;
            // Dynamic programming over the exact degree sum of the other V-1 points.
            for(int j=0;j<4;j++){
                int target=a[j]*(needW-w0)+b[j]*(needRole-w0);
                array<int,60> dp,tmp;dp.fill(bad);dp[0]=0;int deficit=15*V-220;
                for(int i=0;i<V-1;i++){tmp.fill(bad);for(int v=dom[i];v;v&=v-1){int h=countr_zero(unsigned(v)),loss=9-h;
                    for(int r=0;r+loss<=deficit;r++)if(dp[r]!=bad)tmp[r+loss]=max(tmp[r+loss],dp[r]+val[i][h][j]);}dp=tmp;}
                if(dp[deficit]<target)return true;
            }
            return false;
        };
        if(impossible(12,0)){out<<root<<" 0 0\n";cout<<root<<" closed at root"<<endl;continue;}
        set<int> choices(k.begin(),k.end());for(int x=support;x;x&=x-1){int v=x&-x;choices.insert(v);
            for(int y=x&(x-1);y;y&=y-1)choices.insert(v|(y&-y));}
        for(int m=1;m<=6;m++){int mask=0;for(int i=0;i<V-1;i++)if(mult[i]>=m)mask|=1<<i;if(mask)choices.insert(mask);}
        for(int i=0;i<V-1;i++)if(mult[i]>=3)for(int j=0;j<i;j++)if(mult[j]>=3)for(int t=0;t<j;t++)if(mult[t]>=3)choices.insert((1<<i)|(1<<j)|(1<<t));
        for(int m=1;m<=6;m++){int mask=0;for(int j=0;j<V-1;j++)if(mult[j]>=m)mask|=1<<j;
            if(mask)for(int i=0;i<V-1;i++)if(mult[i])choices.insert(mask|(1<<i));}
        int best=0;for(int e=12;e<=15;e++){vector<int> published;
            for(int mask:choices)if(none_of(published.begin(),published.end(),[&](int s){return (mask&s)==s;})&&impossible(e,mask)){
                out<<root<<" "<<e<<" "<<mask<<"\n";published.push_back(mask);best=e;}}
        cout<<root<<" best "<<best<<endl;
    }
}
