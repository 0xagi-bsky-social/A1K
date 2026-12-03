// Complete ordered reciprocal token words, matching the edge-overlap pattern of each common link.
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
using T=array<int,3>;using Word=array<unsigned short,6>;using RoleKey=pair<int,Word>;
int triKey(T s){return s[0]*64+s[1]*8+s[2];}
int signature(const vector<int>& es){int code=0,k=0;for(int i=0;i<int(es.size());i++)for(int j=0;j<i;j++)code|=bool(es[i]&es[j])<<k++;return code+(int(es.size())<<15);}
int main(int argc,char**argv){assert(argc==8);int V=stoi(argv[1]),forbid=stoi(argv[2]);ifstream tok(argv[3]),all(argv[4]),cells(argv[5],ios::binary),wanted(argv[6]);ofstream log(argv[7]);assert(tok&&all&&cells&&wanted&&log);
    array<int,4> t;map<array<int,4>,int> ids;vector<int> grades;
    while(tok>>t[0]>>t[1]>>t[2]>>t[3]){ids[t]=grades.size();grades.push_back(t[0]);}
    auto token=[&](int d,T m){sort(m.begin(),m.end());return ids.at({d,m[0],m[1],m[2]});};
    auto paircode=[](int t,int tag){return 1+8*t+tag;};auto grade=[&](int c){return grades[(c-1)/8];};
    array<set<T>,512> rows;array<uint8_t,16> c;
    while(cells.read(reinterpret_cast<char*>(c.data()),16)){
        array<int,4>D{};for(int m=0;m<16;m++)for(int i=0;i<4;i++)if(m>>i&1)D[i]+=c[m];
        if(*min_element(D.begin(),D.end())<8||count(D.begin(),D.end(),15)!=1)continue;
        int n15=count(D.begin(),D.end(),15),n14=count(D.begin(),D.end(),14);
        if((forbid==1&&n15>1)||(forbid==2&&n15)||(forbid==3&&n15+n14>1)||(forbid==4&&n15&&n15+n14>1))continue;
        bool ok=true;for(int i=0;i<4;i++){int H=2*c[0];for(int j=0;j<4;j++)if(j!=i)H+=c[1<<j];if(H>60)ok=false;
            for(int j=0;j<i;j++){int pair=(1<<i)|(1<<j),n=0;for(int m=0;m<16;m++)if((m&pair)==pair)n+=c[m];if(D[i]+D[j]<max(19,16+n))ok=false;}}
        if(!ok)continue;array<int,4> tt{};for(int i=0;i<4;i++){T m;int p=0;for(int j=0;j<4;j++)if(i!=j)m[p++]=c[(1<<i)|(1<<j)]+4*c[15^(1<<j)];tt[i]=token(D[i],m);}
        array<int,4>a{0,1,2,3};do{int x=a[3];if(D[x]!=15)continue;T raw,opts;
            for(int k=0;k<3;k++){int j=a[k],s=c[(1<<x)|(1<<j)];raw[k]=s+4*c[15^(1<<j)];opts[k]=paircode(tt[j],s+4*c[15^(1<<x)]);}
            rows[triKey(raw)].insert(opts);
        }while(next_permutation(a.begin(),a.end()));
    }
    map<int,set<Word>> store;vector<vector<int>> eights;int idx=0;
    for(string row;getline(all,row);){istringstream in(row);int d;in>>d;vector<int>K(d);int used=0;for(auto& e:K){in>>e;used|=e;}
        if(d==15)eights.push_back(K);if(d<8||d>14||int(bit_width(unsigned(used)))>=V)continue;
        array<vector<pair<int,int>>,17> marked;
        for(int r:K){T tg,sv;int n=0;for(int m=r;m;m&=m-1){int b=m&-m,k=0;for(int f:K)if(r!=f)k+=int((r&f)==b)+4*int((r&f)==(r^b));tg[n]=k;sv[n++]=countr_zero(unsigned(b));}
            int t=token(d,tg);for(int j=0;j<3;j++)marked[sv[j]].push_back({r^(1<<sv[j]),paircode(t,tg[j])});}
        for(auto& mark:marked)if(!mark.empty()){
            vector<int> ord(mark.size());for(int j=0;j<int(ord.size());j++)ord[j]=j;assert(ord.size()<=6);
            do{Word w{};vector<int> edges;for(int z=0;z<int(ord.size());z++){auto [e,k]=mark[ord[z]];edges.push_back(e);w[z]=k;}
                store[signature(edges)].insert(w);
            }while(next_permutation(ord.begin(),ord.end()));
        }
    }
    map<pair<int,int>,vector<Word>> first;
    for(auto& [s,ws]:store)for(auto& w:ws)for(int j=0;j<s>>15;j++)first[{s,16384*j+w[j]}].push_back(w);
    store.clear();map<RoleKey,bool> cache;
    auto present=[&](int s,const Word& w){RoleKey key{s,w};auto it=cache.find(key);if(it!=cache.end())return it->second;
        const vector<Word>* bank=nullptr;for(int j=0;j<s>>15;j++)if(w[j]){auto iter=first.find({s,16384*j+w[j]});
            if(iter==first.end())return false;if(!bank||iter->second.size()<bank->size())bank=&iter->second;}
        if(!bank)return true;bool ok=false;for(auto& q:*bank){bool yes=true;for(int j=0;j<s>>15;j++)if(w[j]&&q[j]!=w[j])yes=false;if(yes){ok=true;break;}}
        if(cache.size()<80000)cache.emplace(key,ok);return ok;};
    int n0=0,n1=0,n2=0,nr=0;for(string l;getline(wanted,l);){
        istringstream in(l);int id,original,without;in>>id>>original>>without;if(forbid&&!without)continue;
        auto& K=eights.at(id);array<int,17> sig{},size{};array<T,15> loc,slot;vector<const set<T>*> choices;
        array<vector<int>,17> edges;int span=0;
        for(int i=0;i<15;i++){int r=K[i];T tags;int n=0;
            for(int m=r;m;m&=m-1){int b=m&-m,j=countr_zero(unsigned(b)),v=0;for(int f:K)if(f!=r)v+=int((f&r)==b)+4*int((f&r)==(r^b));
                loc[i][n]=j;slot[i][n]=edges[j].size();edges[j].push_back(r^b);tags[n++]=v;span=max(span,j+1);}
            choices.push_back(&rows[triKey(tags)]);
        }
        for(int j=0;j<span;j++)sig[j]=signature(edges[j]);
        array<Word,17> assigned{};int nodes=0;
        auto go=[&](auto&& self,int unseen)->int{
            if(++nodes>20000)return 2;int lo=15,hi=15;for(int j=0;j<V-1;j++){int dg=0;for(int x:assigned[j])if(x){dg=grade(x);break;}
                lo+=dg?dg:8;hi+=dg?dg:15;}if(lo>220||hi<220)return 0;if(!unseen)return 1;
            int pick=-1;vector<T> good;
            for(int m=unseen;m;m&=m-1){int i=countr_zero(unsigned(m));vector<T> options;
                for(auto& z:*choices[i]){bool ok=true;for(int k=0;k<3;k++){int a=loc[i][k];auto w=assigned[a];w[slot[i][k]]=z[k];if(!present(sig[a],w)){ok=false;break;}}
                    if(ok)options.push_back(z);}
                if(options.empty())return 0;if(pick<0||options.size()<good.size()){pick=i;good=move(options);}}
            for(auto z:good){for(int k=0;k<3;k++)assigned[loc[pick][k]][slot[pick][k]]=z[k];
                int r=self(self,unseen^(1<<pick));for(int k=0;k<3;k++)assigned[loc[pick][k]][slot[pick][k]]=0;
                if(r)return r;}return 0;};
        int ans=go(go,32767);n0+=ans==0;n1+=ans==1;n2+=ans==2;nr++;log<<id<<" "<<ans<<" "<<nodes<<"\n";
        if(nr%100==0){log.flush();cout<<nr<<" zero "<<n0<<" local "<<n1<<" quota "<<n2<<endl;}
    }cout<<"total "<<nr<<" zero "<<n0<<" local "<<n1<<" quota "<<n2<<endl;
}
