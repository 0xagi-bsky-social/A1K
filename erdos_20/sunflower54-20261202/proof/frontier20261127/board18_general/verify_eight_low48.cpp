// Reconstruct the three remaining eight-links independently from labelled row types.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Triple=array<int,3>;using Four=array<int,4>;using Hist=array<int,8>;
using Records=map<Triple,set<Triple>>;
constexpr int deg(int v){return v;}
bool legal(const array<Triple,4>&m,const array<array<int,4>,4>&k){
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j){
        if(m[i][k[i][j]]%4!=m[j][k[j][i]]%4)return false;
        for(int l=0;l<4;l++)if(l!=i&&l!=j&&m[i][k[i][j]]/4!=m[l][k[l][j]]/4)return false;
    }
    return true;
}
vector<Four> alphabet;
Records readRows(const char* filename,int n,int site){
    ifstream src(filename);assert(src);set<Four> unique;string l;
    while(getline(src,l)){istringstream ss(l);Four r;for(int &t:r)ss>>t;sort(r.begin(),r.end());unique.insert(r);}
    Records out;unsigned used=0,layouts=0;
    for(auto r:unique){
        array<int,4>d,u,w;int sw=0,su=0;
        for(int i=0;i<4;i++){
            auto f=alphabet.at(r[i]);d[i]=f[0];u[i]=f[0]-1;int tr=0;
            for(int j=1;j<4;j++){u[i]-=f[j]/4+f[j]%4;tr+=f[j]/4;}
            sw+=3*(d[i]+u[i])-tr;su+=u[i];
        }
        if(find(d.begin(),d.end(),site)==d.end())continue;
        auto sorted=d;sort(sorted.begin(),sorted.end());if(sorted[0]+sorted[1]<n-36)continue;
        assert(sw%6==0);int g=n+1-sw/6;bool ok=true;for(int i=0;i<4;i++)if(d[i]<=n-48&&2*g+su-u[i]>59)ok=false;
        if(!ok)continue;used++;
        array<array<int,4>,4>ind{};array<Triple,4> mat{};
        for(int i=0;i<4;i++){int pos=0;for(int j=0;j<4;j++)if(j!=i)ind[i][j]=pos++;}
        auto finish=[&](){if(!legal(mat,ind))return;layouts++;
            for(int i=0;i<4;i++)if(d[i]==site){Triple vs{};int p=0;for(int j=0;j<4;j++)if(j!=i)vs[p++]=j;
                do{Triple key,vals;for(int j=0;j<3;j++){key[j]=mat[i][ind[i][vs[j]]];vals[j]=d[vs[j]];}out[key].insert(vals);}while(next_permutation(vs.begin(),vs.end()));
            }
        };
        auto go=[&](auto&&self,int i)->void{
            if(i==4){finish();return;}auto t=alphabet[r[i]];mat[i]={t[1],t[2],t[3]};
            do{self(self,i+1);}while(next_permutation(mat[i].begin(),mat[i].end()));
        };go(go,0);
    }
    cout<<"order "<<n<<" ordinary low-site rows "<<used<<" labelled framings "<<layouts<<" rooted port words "<<out.size()<<endl;return out;
}
Triple tag(const vector<int>&eg,int row,const Triple&v,int removed){
    Triple marks{};for(int i=0;i<3;i++){
        int single=0,opposite=0;
        for(int k=0;k<int(eg.size());k++)if(k!=row&&k!=removed){int z=eg[k]&eg[row];
            single+=z==(1<<v[i]);opposite+=z==(eg[row]^(1<<v[i]));}
        marks[i]=single+4*opposite;
    }return marks;
}
int main(int argc,char**argv){
    if(argc!=5)return 2;ifstream words(argv[1]);Four f;while(words>>f[0]>>f[1]>>f[2]>>f[3])alphabet.push_back(f);
    auto lo=readRows(argv[2],55,7),hi=readRows(argv[3],56,8);ifstream links(argv[4]);assert(links);
    string str;int id=-1;
    while(getline(links,str)){istringstream ss(str);int d;ss>>d;if(d!=8)continue;
        ++id;if(id!=587&&id!=1602&&id!=6940)continue;
        vector<int>e;int support=0;for(int z;ss>>z;){e.push_back(z);support|=z;}assert(e.size()==8);
        vector<int>pasch;int unseen=255;
        while(unseen){int mask=unseen&-unseen,old=0,used=0;while(old!=mask){old=mask;used=0;for(int k=0;k<8;k++)if(mask&(1<<k))used|=e[k];
            for(int k=0;k<8;k++)if(e[k]&used)mask|=1<<k;}unseen&=~mask;if(popcount(unsigned(mask))==4&&popcount(unsigned(used))==6){
             bool isPasch=true;for(int x=0;x<8;x++)for(int y=x+1;y<8;y++)if((mask&(1<<x))&&(mask&(1<<y)))isPasch&=popcount(unsigned(e[x]&e[y]))==1;
             for(int v=used;v;v&=v-1){int c=0;for(int j=0;j<8;j++)if(mask&(1<<j))c+=bool(e[j]&(v&-v));isPasch&=c==2;}if(isPasch)pasch.push_back(used);
        }}
        array<Triple,8>vertices;array<vector<Triple>,8>domain; 
        for(int j=0;j<8;j++){Triple v;int k=0;for(int x=e[j];x;x&=x-1)v[k++]=countr_zero(unsigned(x));vertices[j]=v;
            for(auto values:hi[tag(e,j,v,-1)]){
                bool good=true;
                for(int a=0;a<3;a++){int count=0;for(int row:e)count+=bool(row&(1<<v[a]));if(values[a]+8 < (count>1?21:20))good=false;}
                for(int del=0;del<8;del++)if(del!=j){auto adj=values;
                  for(int a=0;a<3;a++)adj[a]-=bool(e[del]&(1<<v[a]));if(!lo[tag(e,j,v,del)].count(adj))good=false;}
                if(good)domain[j].push_back(values);
            }
        }
        array<int,24>paint{};map<Hist,int> hist;
        auto search=[&](auto&&self,int done)->void{
           if(done==255){for(int p:pasch){int n=0;for(int x=p;x;x&=x-1)n+=paint[countr_zero(unsigned(x))]==15;if(n<2)return;}
              Hist h{};int s=8;for(int x=support;x;x&=x-1){int d=paint[countr_zero(unsigned(x))];s+=d;h.at(d-8)++;}
              int rest=17-popcount(unsigned(support));if(s+8*rest<=224&&s+15*rest>=224)hist[h]++;return;}
           vector<Triple> opts;int best=-1;
           for(int j=0;j<8;j++)if(!(done&(1<<j))){vector<Triple> current;for(auto v:domain[j]){
                bool ok=true;for(int k=0;k<3;k++){int a=paint[vertices[j][k]];if(a&&a!=v[k])ok=false;}if(ok)current.push_back(v);}
                if(current.empty())return;if(best<0||current.size()<opts.size()){best=j;opts.swap(current);}
           }
           for(auto v:opts){auto saved=paint;for(int j=0;j<3;j++)paint[vertices[best][j]]=v[j];self(self,done|(1<<best));paint=saved;}
        };search(search,0);
        int sum=0;for(auto [h,c]:hist){cout<<"shape "<<id<<" neighbors";for(int a:h)cout<<' '<<a;cout<<" count "<<c<<'\n';sum+=c;}
        cout<<"root "<<id<<" histograms "<<hist.size()<<" assignments "<<sum<<endl;
    }
}
