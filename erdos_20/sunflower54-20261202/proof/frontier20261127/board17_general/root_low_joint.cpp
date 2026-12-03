// Match full oriented corner arrays across all rows of a fixed low point link.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using V=vector<int>;
V vs(unsigned z){V o;for(;z;z&=z-1)o.push_back(countr_zero(z));return o;}
struct Row{int mask;V pts;array<int,20> tag{};int id;};
struct Star{vector<Row> rows;array<V,20> inc;int d,span,w=0;};
map<array<int,4>,int> tokid;V wtok;vector<Star> stars[15];set<pair<int,int>> good;
int encode(int d,int h,int e0,int e1){return 32*d+16*h+4*e0+e1;}
int entry(int c,int lo,int hi){return lo<hi?(c%16)/4:c%4;}
struct Donor{map<V,int> feasible;vector<set<int>> role;V which;};
Donor mk(const Star& low,int q){
    auto idx=low.inc[q];Donor ret;ret.which=idx;ret.role.resize(idx.size());int target=0;
    for(int i:idx)target|=low.rows[i].mask^(1<<q);
    V names=vs(target);int c=idx.size();
    for(int d=7;d<=14;d++)for(auto& donor:stars[d]){
        if(donor.span>18)continue;
        for(int u=0;u<donor.span;u++){const V& edges=donor.inc[u];if(int(edges.size())!=c)continue;
            bool viable=true;unsigned source=0;for(int i:edges){viable&=good.count({donor.rows[i].id,c})!=0;source|=donor.rows[i].mask^(1<<u);}
            if(!viable||popcount(source)!=int(names.size()))continue;
            V src=vs(source),dst=names;
            do{
                array<int,20> image{},pre{};for(int j=0;j<int(src.size());j++){image[src[j]]=dst[j];pre[dst[j]]=src[j];}
                V out(c,-1);
                for(int ii:edges){auto&r=donor.rows[ii];auto other=vs(r.mask^(1<<u));int mapped=(1<<image[other[0]])|(1<<image[other[1]]);
                    int j=0;for(;j<c;j++)if((low.rows[idx[j]].mask^(1<<q))==mapped)break;
                    if(j==c){viable=false;break;}
                    auto&lr=low.rows[idx[j]];int lowtag=lr.tag[q];
                    if(r.tag[u]%4!=lowtag%4){viable=false;break;}
                    auto dest=vs(mapped);if(r.tag[pre[dest[0]]]/4!=lr.tag[dest[0]]/4||r.tag[pre[dest[1]]]/4!=lr.tag[dest[1]]/4){viable=false;break;}
                    out[j]=encode(d,r.tag[u]/4,r.tag[pre[dest[0]]]%4,r.tag[pre[dest[1]]]%4);
                }
                if(viable){auto it=ret.feasible.find(out);if(it==ret.feasible.end())ret.feasible[out]=donor.w;else it->second=max(it->second,donor.w);
                    for(int j=0;j<c;j++)ret.role[j].insert(out[j]);}
                viable=true;
            }while(next_permutation(dst.begin(),dst.end()));
        }
    }
    return ret;
}
struct Layout{array<int,3>a,tok;int surplus;};
int main(int ac,char**av){
    int lowd=ac>1?stoi(av[1]):3,ix0=ac>2?stoi(av[2]):0,end=ac>3?stoi(av[3]):1000000;
    ifstream tf("../../frontier20261120_push/next/tokens.txt"),sf("../../frontier20261120_push/next/all_links.txt"),lf("low_oriented.txt");if(!tf||!sf||!lf)return 2;
    int d,x,y,z;while(tf>>d>>x>>y>>z){tokid[{d,x,y,z}]=wtok.size();int h=x/4+y/4+z/4,g=x%4+y%4+z%4;wtok.push_back(3*d+3*(d-1-h-g)-h);}
    while(lf>>x)for(int j=0;j<3;j++){lf>>y>>z;good.insert({y,z});}
    string line;while(getline(sf,line)){istringstream in(line);in>>d;if(d>14||d<3)continue;Star s;s.d=d;unsigned span=0;
        while(in>>x){Row r{x,vs(x)};span|=x;for(int q:r.pts)s.inc[q].push_back(s.rows.size());s.rows.push_back(r);}s.span=bit_width(span);
        for(auto& r:s.rows){array<int,4> tag{d};int n=0;for(int q:r.pts){int v=0;for(auto&o:s.rows)if(r.mask!=o.mask)v+=4*((o.mask&r.mask)==(r.mask^(1<<q)))+((o.mask&r.mask)==(1<<q));r.tag[q]=v;tag[++n]=v;}
            sort(tag.begin()+1,tag.end());r.id=tokid.at(tag);s.w+=wtok[r.id];}stars[d].push_back(move(s));}
    for(int root=ix0;root<min(end,int(stars[lowd].size()));root++){
        auto& s=stars[lowd][root];vector<Donor> ds;array<array<int,20>,8> which{};
        for(int q=0;q<s.span;q++){ds.push_back(mk(s,q));for(int j=0;j<int(ds[q].which.size());j++)which[ds[q].which[j]][q]=j;}
        vector<vector<Layout>> layouts(s.d);for(int i=0;i<s.d;i++){
            auto&r=s.rows[i];int u=r.pts[0],v=r.pts[1],p=r.pts[2];
            for(int a:ds[u].role[which[i][u]])for(int b:ds[v].role[which[i][v]])for(int c:ds[p].role[which[i][p]]){
                if(a%32/16!=b%32/16||b%32/16!=c%32/16||entry(a,v,p)!=entry(b,u,p)||entry(a,p,v)!=entry(c,u,v)||entry(b,p,u)!=entry(c,v,u))continue;
                int h0=a%32/16,T=h0;int ht[3],e[3][3]{};array<int,3> t{};
                for(int j=0;j<3;j++){ht[j]=r.tag[r.pts[j]]/4;T+=ht[j];}
                e[0][1]=e[1][0]=entry(a,v,p);e[0][2]=e[2][0]=entry(a,p,v);e[1][2]=e[2][1]=entry(b,p,u);
                int Es=e[0][1]+e[0][2]+e[1][2],degrees=lowd;
                array<int,3> vals{a,b,c};bool legal=true;
                for(int j=0;j<3;j++){
                    int q=r.pts[j];int de=vals[j]/32,ex=r.tag[q]%4;Es+=ex;degrees+=de;
                    array<int,4> tag{de,4*h0+ex};int nn=1;for(int k=0;k<3;k++)if(k!=j)tag[++nn]=4*ht[k]+e[j][k];
                    int minimum=1+T-ht[j]+ex+e[j][(j+1)%3]+e[j][(j+2)%3];if(de<minimum||de-minimum>10)legal=false;
                    sort(tag.begin()+1,tag.end());if(!tokid.count(tag)){legal=false;break;}t[j]=tokid.at(tag);
                }
                int m=59+Es+2*T-degrees;
                if(legal&&m>=0&&m<=20){int price=wtok[r.id];for(int k:t)price+=wtok[k];if(price!=6*(57-m))return 4;layouts[i].push_back({vals,t,price-222});}
            }
        }
        vector<V> state(s.span);for(int u=0;u<s.span;u++)state[u].assign(s.inc[u].size(),-1);
        V choice(s.d);map<V,int> cert;uint64_t leaves=0;
        auto dfs=[&](auto&&self,int i)->void{
            if(i==s.d){++leaves;V features;int bonus=0;
                for(int q=0;q<s.span;q++){int degree=state[q][0]/32;features.push_back(degree);bonus+=ds[q].feasible.at(state[q]);}
                for(int k=0;k<s.d;k++){auto a=layouts[k][choice[k]];V group;for(int j=0;j<3;j++){int q=s.rows[k].pts[j];group.push_back(8*a.tok[j]+s.inc[q].size());}sort(group.begin(),group.end());group.insert(group.begin(),s.rows[k].id);
                    // Sort individual row signatures in the fixed low-link order.
                    features.insert(features.end(),group.begin(),group.end());}
                auto it=cert.find(features);if(it==cert.end())cert.emplace(move(features),bonus);else it->second=max(it->second,bonus);return;
            }
            for(int j=0;j<int(layouts[i].size());j++){auto &r=s.rows[i];auto &a=layouts[i][j];bool ok=true;
                for(int k=0;k<3;k++){int q=r.pts[k],pos=which[i][q];state[q][pos]=a.a[k];
                    if(pos==int(state[q].size())-1&&!ds[q].feasible.count(state[q]))ok=false;
                    else if(pos>0&&state[q][0]/32!=a.a[k]/32)ok=false;}
                if(ok){choice[i]=j;self(self,i+1);}
                for(int q:r.pts)state[q][which[i][q]]=-1;
            }
        };dfs(dfs,0);
        cout<<"root "<<root<<" degree "<<s.d<<" span "<<s.span<<" row options";for(auto&v:layouts)cout<<' '<<v.size();
        cout<<" joint assignments "<<leaves<<" compressed "<<cert.size()<<endl;
        ofstream out("lowjoint_"+to_string(lowd)+"_"+to_string(root)+".txt");for(auto&[v,w]:cert){out<<w;for(int j:v)out<<' '<<j;out<<'\n';}
    }
}
