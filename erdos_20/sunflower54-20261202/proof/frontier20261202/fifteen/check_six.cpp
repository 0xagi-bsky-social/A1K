// Replay the signed pair-count certificate directly from its two raw tables.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <climits>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using Word=array<int,8>;  // centre degree, then paired (local tag, outer degree)
using Catalogue=vector<vector<int>>;
void normalize(Word& w){
    array<pair<int,int>,3> a{};
    for(int i=0;i<3;i++)a[i]={w[1+2*i],w[2+2*i]};
    sort(a.begin(),a.end());
    for(int i=0;i<3;i++){w[1+2*i]=a[i].first;w[2+2*i]=a[i].second;}
}
int graphCode(const vector<int>& k,int a){
    array<int,17> parent{},deg{}; for(int i=0;i<17;i++)parent[i]=i;
    auto find=[&](int v){while(parent[v]!=v)v=parent[v];return v;};
    for(int row:k)if((row>>a)&1){
        int edge=row^(1<<a),u=countr_zero(unsigned(edge)),v=bit_width(unsigned(edge))-1;
        assert(u!=v&&edge==((1<<u)|(1<<v)));
        deg[u]++;deg[v]++;parent[find(v)]=find(u);
    }
    array<int,17> num{},sum{};
    for(int t=0;t<17;t++)if(deg[t]){int p=find(t);num[p]++;sum[p]+=deg[t];}
    vector<int> digits;for(int i=0;i<17;i++)if(num[i])digits.push_back(8*num[i]+sum[i]/2);
    sort(digits.begin(),digits.end());int code=0;for(int digit:digits)code=64*code+digit;return code;
}
int main(int argc,char**argv){
    assert(argc==4);ifstream bins(argv[1],ios::binary),roots(argv[2]),prices(argv[3]);assert(bins&&roots&&prices);
    array<unsigned char,16> c;set<Word> allowed;int count=0;
    while(bins.read(reinterpret_cast<char*>(c.data()),c.size())){
        count++;int deg[4]{};
        for(int m=0;m<16;m++)for(int i=0;i<4;i++)deg[i]+=(m>>i&1)*c[m];
        for(int i=0;i<4;i++)if(deg[i]<=9){
            Word w{};w[0]=deg[i];int n=1;
            for(int j=0;j<4;j++)if(j!=i){w[n++]=c[(1<<i)|(1<<j)]+4*c[15-(1<<j)];w[n++]=deg[j];}
            normalize(w);allowed.insert(w);
        }
    }
    assert(count==230175);
    array<Catalogue,16> all;
    string line;while(getline(roots,line)){istringstream s(line);int d;s>>d;if(d<=15){vector<int> k;for(int r;s>>r;)k.push_back(r);assert(int(k.size())==d);all[d].push_back(k);}}
    assert(all[6].size()==858&&all[15].size()==67);
    int tariffID=0;
    while(getline(prices,line)){
        istringstream s(line);int want,entries;s>>want>>entries;array<int,16> H{};for(int i=0;i<18;i++){int u;s>>u;++H[u];}
        map<pair<int,int>,int> p;for(int j=0;j<entries;j++){int d,k,v;s>>d>>k>>v;p[{d,k}]=v;}
        auto get=[&](int d,int k){auto it=p.find({d,k});return it==p.end()?0:it->second;};
        array<int,16> maximum;maximum.fill(INT_MIN);
        for(int d=6;d<=15;d++)if(H[d])for(int id=0;id<int(all[d].size());id++){
            if(d==6&&id!=231)continue;
            auto& k=all[d][id];int span=0;
            for(int r:k)span=max(span,int(bit_width(unsigned(r))));
            if(span>(d<=9?12:17))continue;
            array<int,17> code{},used{};
            for(int a=0;a<17;a++){code[a]=graphCode(k,a);for(int i=0;i<d;i++)if(k[i]>>a&1)used[a]|=1<<i;}
            if(d>=14){
                auto choose=[&](auto&& self,int a,int left,int seen,int val)->void{
                    if(left==0){maximum[d]=max(maximum[d],val);return;}
                    for(int j=a;j+left<=17;j++)if(!(seen&used[j]))
                        self(self,j+1,left-1,seen|used[j],val+get(d,code[j]));
                };choose(choose,0,6,0,0);continue;
            }
            vector<array<int,3>> xs,ts;
            for(int row:k){array<int,3>x{},t{};int n=0;
                for(int j=0;j<span;j++)if(row>>j&1){
                    x[n]=j;
                    for(int other:k)if(other!=row){int meet=row&other;
                        if(meet==(1<<j))++t[n];if(meet==(row^(1<<j)))t[n]+=4;
                    }n++;
                }assert(n==3);xs.push_back(x);ts.push_back(t);
            }
            for(int m=0;m<4096;m++)if(popcount(unsigned(m))==H[14]){
                bool good=true;for(int i=0;i<d;i++){Word w{};w[0]=d;
                    for(int j=0;j<3;j++){w[2*j+1]=ts[i][j];w[2*j+2]=15-(m>>xs[i][j]&1);}
                    normalize(w);if(!allowed.count(w)){good=false;break;}
                }
                if(good){int val=0;for(int a=0;a<12;a++)val-=get(15-(m>>a&1),code[a]);maximum[d]=max(maximum[d],val);}
            }
        }
        int total=0;cout<<"tariff "<<++tariffID<<" maxima";
        for(int d=6;d<=15;d++)if(H[d]){assert(maximum[d]!=INT_MIN);cout<<" "<<d<<"/"<<maximum[d];total+=H[d]*maximum[d];}
        cout<<" total "<<total<<" claimed "<<want<<endl;assert(total==want&&total<0);
    }assert(tariffID==6);
}
