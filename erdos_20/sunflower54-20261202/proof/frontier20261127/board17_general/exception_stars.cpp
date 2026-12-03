// All admissible simultaneous exceptional neighbor assignments in a complete site link.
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
using namespace std;using V=vector<int>;
V verts(unsigned r){V z;for(;r;r&=r-1)z.push_back(countr_zero(r));return z;}
int graph(const V& rows,int v){
    int adj[20]{},used=0;for(int r:rows)if(r>>v&1){auto edge=verts(r^(1<<v));int a=edge[0],b=edge[1];adj[a]|=1<<b;adj[b]|=1<<a;used|=(1<<a)|(1<<b);}
    V parts;while(used){int a=used&-used,F=a,front=a,twice=0;
        while(front){int n=0;for(int v:verts(front)){n|=adj[v];twice+=popcount(unsigned(adj[v]));}front=n&~F;F|=front;}
        used&=~F;parts.push_back(8*popcount(unsigned(F))+twice/2);
    }sort(parts.begin(),parts.end());int key=0;for(int z:parts)key=64*key+z;return key;
}
int main(int argc,char**argv){
    int target=argc>1?stoi(argv[1]):-1;map<array<int,4>,int> names;V W;
    ifstream t("../../frontier20261120_push/next/tokens.txt"),p("exception_ports.txt"),s("../../frontier20261120_push/next/all_links.txt");
    if(!t||!s||!p)return 2;int d,x,y,z;while(t>>d>>x>>y>>z){names[{d,x,y,z}]=W.size();int h=x/4+y/4+z/4;W.push_back(3*d+3*(d-1-h-x%4-y%4-z%4)-h);}
    map<V,int> port;set<array<int,3>> necessary;string line;
    while(getline(p,line)){istringstream in(line);int id,a;in>>id;V k;while(in>>a)k.push_back(a);port[k]=id;for(int j=2;j<int(k.size());j++)necessary.insert({k[0],k[1],k[j]});}
    map<V,int> bank;uint64_t leaf=0;int roots=0,maxn[15]{};maxn[3]=2;maxn[7]=2;maxn[8]=1;
    while(getline(s,line)){
        istringstream in(line);in>>d;if(d!=target)continue;V rows,tk;int m=0;while(in>>x){rows.push_back(x);m|=x;}int span=bit_width(unsigned(m));int weight=0;array<V,20> at;int shape[20]{};
        for(int i=0;i<d;i++){array<int,4> tag{d};int j=0;for(int q:verts(rows[i])){int z=0;at[q].push_back(i);
            for(int v:rows)if(v!=rows[i])z+=4*int((rows[i]&v)==(rows[i]^(1<<q)))+int((rows[i]&v)==(1<<q));tag[++j]=z;}
            sort(tag.begin()+1,tag.end());tk.push_back(names.at(tag));weight+=W[tk.back()];}
        array<V,20> options;V order;for(int q=0;q<span;q++){
            shape[q]=graph(rows,q);for(int a:{3,7,8}){if(a==d&&maxn[a]<2)continue;bool ok=true;for(int r:at[q])if(!necessary.count({d,tk[r],16*a+(int)at[q].size()})){ok=false;break;}
                if(ok)options[q].push_back(a);}
            if(!options[q].empty())order.push_back(q);
        }
        array<int,20> assign{};for(int j=0;j<span;j++)assign[j]=14;int count[15]{};if(d!=14)count[d]++;
        auto visit=[&](auto&&self,int k,int marked)->void{
            if(k<int(order.size())){
                self(self,k+1,marked);int q=order[k];
                for(int a:options[q])if(count[a]<maxn[a]){count[a]++;assign[q]=a;self(self,k+1,marked+1);assign[q]=14;count[a]--;}
                return;
            }
            if(span-marked>14-int(d==14))return;
            V ports,pairs;
            for(int i=0;i<d;i++){V marks;for(int v:verts(rows[i]))if(assign[v]!=14)marks.push_back(16*assign[v]+int(at[v].size()));
                if(marks.empty()&&d==14)continue;
                sort(marks.begin(),marks.end());V key{d,tk[i]};key.insert(key.end(),marks.begin(),marks.end());
                auto it=port.find(key);if(it==port.end())return;ports.push_back(it->second);
            }
            for(int q=0;q<span;q++){int a=assign[q];if(d==a)continue;
                int lo=min(a,d),hi=max(a,d);int code=1+((lo*16+hi)*4096+shape[q]);pairs.push_back((d<a?1:-1)*code);}
            sort(ports.begin(),ports.end());sort(pairs.begin(),pairs.end());V key{int(ports.size())};key.insert(key.end(),ports.begin(),ports.end());key.insert(key.end(),pairs.begin(),pairs.end());
            auto it=bank.find(key);if(it==bank.end())bank[move(key)]=weight;else it->second=max(it->second,weight);leaf++;
        };visit(visit,0,0);++roots;
    }
    ofstream out("exception_stars_"+to_string(target)+".txt");for(auto&[v,w]:bank){out<<w;for(int a:v)out<<' '<<a;out<<'\n';}
    cout<<"degree "<<target<<" physical "<<roots<<" legal decorated assignments "<<leaf<<" grouped columns "<<bank.size()<<endl;
}
