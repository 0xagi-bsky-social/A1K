// Canonical projection of complete links with one distinguished high site.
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
using Vec=vector<int>;
Vec vertices(unsigned mask){Vec v;for(;mask;mask&=mask-1)v.push_back(countr_zero(mask));return v;}
map<vector<Vec>,int> shapeIds;
int shape(const vector<vector<int>>&components, unsigned color){
    vector<Vec> sig;
    for(const auto& order:components){
        int cyc=order[0],l=int(order.size()-1);Vec seq;
        for(int i=1;i<=l;i++)seq.push_back((color>>order[i])&1);
        Vec least=seq;
        for(int s=0;s<2;s++){
            reverse(seq.begin(),seq.end());for(int i=0;i<(cyc?l:1);i++){
                least=min(least,seq);if(cyc)rotate(seq.begin(),seq.begin()+1,seq.end());
            }
        }
        least.insert(least.begin(),cyc);sig.push_back(least);
    }
    sort(sig.begin(),sig.end());auto it=shapeIds.find(sig);if(it!=shapeIds.end())return it->second;
    int id=shapeIds.size();shapeIds[sig]=id;return id;
}
struct Pair{
    unsigned active=0;vector<Vec> comps;map<unsigned,int> memo;
    int get(unsigned colors){
        colors &=active;auto it=memo.find(colors);if(it!=memo.end())return it->second;
        return memo[colors]=shape(comps,colors);
    }
    void init(const Vec&rs,int q){
        map<int,Vec> graph;for(int r:rs)if(r&(1<<q)){
            int pair=r^(1<<q);Vec ab=vertices(pair);active|=pair;
            graph[ab[0]].push_back(ab[1]);graph[ab[1]].push_back(ab[0]);
        }
        unsigned unseen=active;
        while(unseen){
            int a=countr_zero(unseen);
            unsigned component=1u<<a,wave=component;
            while(wave){unsigned more=0;for(int v:vertices(wave))for(int j:graph[v])more|=1u<<j;
                wave=more&~component;component|=wave;}
            unseen&=~component;bool cycle=true;for(int j:vertices(component))if(graph[j].size()==1){a=j;cycle=false;break;}
            int prev=-1,cur=a;Vec ord{cycle};
            do{ord.push_back(cur);int n=-1;for(int b:graph[cur])if(b!=prev){n=b;break;}
                prev=cur;cur=n;}while(cur>=0&&cur!=a);
            comps.push_back(ord);
        }
    }
};
int main(){
    ifstream fi("../../frontier20261120_push/next/tokens.txt");ifstream link("../../frontier20261120_push/next/all_links.txt");ifstream layouts("low_oriented.txt");
    if(!fi||!link||!layouts)return 2;
    map<array<int,4>,int> ids;vector<int> B;int d,x,y,z;
    while(fi>>d>>x>>y>>z){ids[{d,x,y,z}]=B.size();int h=x/4+y/4+z/4,g=x%4+y%4+z%4;B.push_back(3*d+3*(d-1-h-g)-h);}
    set<pair<int,int>> good;int q;while(layouts>>q)for(int i=0;i<3;i++){int t,c;layouts>>t>>c;good.insert({t,c});}
    map<Vec,int> bank;shape({},0);string line;
    while(getline(link,line)){
        istringstream in(line);in>>d;if(d<3||d>14)continue;Vec rs;unsigned all=0;
        while(in>>x){rs.push_back(x);all|=x;}
        int S=bit_width(all);if(S>18)continue;
        array<Vec,18> at;Vec ts;int W=0;
        for(int i=0;i<d;i++){int r=rs[i];array<int,4> tag{d};int j=0;
            for(int v:vertices(r)){int val=0;for(int rr:rs)if(rr!=r)
                val+=4*int((rr&r)==(r^(1<<v)))+int((rr&r)==(1<<v));
                tag[++j]=val;at[v].push_back(i);}
            sort(tag.begin()+1,tag.end());if(!ids.count(tag))return 4;ts.push_back(ids[tag]);W+=B[ts.back()];
        }
        array<Pair,18> ps;for(int i=0;i<S;i++)ps[i].init(rs,i);
        auto add=[&](Vec key){auto it=bank.find(key);if(it==bank.end())bank.emplace(move(key),W);else it->second=max(it->second,W);};
        if(d<=6){
            for(int a=-1;a<S;a++){unsigned A=a<0?0:1u<<a;Vec buf{0,d,S,int(a>=0)},ports,tokes;
                for(int i=0;i<d;i++)tokes.push_back(2*ts[i]+int(bool(rs[i]&A)));
                for(int i=0;i<S;i++)ports.push_back(2*ps[i].get(A)+int(i==a));
                sort(ports.begin(),ports.end());sort(tokes.begin(),tokes.end());
                buf.insert(buf.end(),tokes.begin(),tokes.end());buf.insert(buf.end(),ports.begin(),ports.end());add(move(buf));
            }
        }else{
            Vec opts;array<unsigned,18> masks{};for(int i=0;i<S;i++){bool ok=true;for(int j:at[i]){masks[i]|=1u<<j;ok&=good.count({ts[j],at[i].size()})!=0;}if(ok)opts.push_back(i);}
            auto build=[&](auto&&self,int start,unsigned M,unsigned used,int n)->void{
                Vec normal=vertices(all&~M);
                auto marks=[&](int root,int a){
                    unsigned A=a<0?0:1u<<a;vector<Vec> groups;for(int v:vertices(M)){
                        Vec g{ps[v].get(A),int(at[v].size())},row;for(int j:at[v])row.push_back(2*ts[j]+int(root||bool(rs[j]&A)));
                        sort(row.begin(),row.end());g.insert(g.end(),row.begin(),row.end());groups.push_back(g);}
                    sort(groups.begin(),groups.end());Vec fl;for(auto &g:groups)fl.insert(fl.end(),g.begin(),g.end());return fl;
                };
                for(int a=-1;a<S;a++){if(a>=0&&(M>>a&1))continue;
                    Vec buf{1,d,S,int(a>=0),a<0?0:ps[a].get(M),n};auto z=marks(0,a);buf.insert(buf.end(),z.begin(),z.end());add(move(buf));}
                Vec buf{2,d,S,n};auto z=marks(1,-1);buf.insert(buf.end(),z.begin(),z.end());Vec high;
                for(int v:normal)high.push_back(ps[v].get(M));sort(high.begin(),high.end());buf.insert(buf.end(),high.begin(),high.end());add(move(buf));
                if(n==4)return;for(int i=start;i<int(opts.size());i++){int v=opts[i];if(!(used&masks[v]))self(self,i+1,M|(1u<<v),used|masks[v],n+1);}
            };build(build,0,0,0,0);
        }
    }
    ofstream out("nineteen_color_bank.txt");for(auto &[s,w]:bank){out<<w;for(int a:s)out<<' '<<a;out<<'\n';}
    cout<<"maximal compact colored descriptors "<<bank.size()<<" canonical marked pair graphs "<<shapeIds.size()<<endl;
}
