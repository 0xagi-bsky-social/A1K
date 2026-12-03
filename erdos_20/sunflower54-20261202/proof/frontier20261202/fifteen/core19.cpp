// Every candidate for the complete link at y has an x-anchored embedding of all shared rows.
// Compare the marked y,z common graph from its two endpoint stars, simultaneously for all pairs.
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
#include <vector>
using namespace std;
using T=array<int,3>;using Vec=vector<int>;using U=unsigned long long;
int pack(T a){return 64*a[0]+8*a[1]+a[2];}
Vec verts(int m){Vec a;for(;m;m&=m-1)a.push_back(countr_zero(unsigned(m)));return a;}
struct Link {Vec k;int d;};
struct Role{int ix,x;Vec edges,token;};
int shape(const Vec& es){
    Vec todo=es,digits;while(!todo.empty()){
        int used=todo.back(),n=0;bool again=true;while(again){again=false;for(int j=int(todo.size())-1;j>=0;j--)if(used&todo[j]){
            used|=todo[j];++n;todo.erase(todo.begin()+j);again=true;}}
        digits.push_back(8*popcount(unsigned(used))+n);}
    sort(digits.begin(),digits.end());int k=0;for(int c:digits)k=64*k+c;return k;
}
int main(int argc,char**argv){assert(argc==8);int V=stoi(argv[1]),mode=stoi(argv[2]);int core=0;set<int> exhausted;ifstream toks(argv[3]),all(argv[4]),cells(argv[5],ios::binary),wanted(argv[6]);ofstream res(argv[7]);assert(toks&&all&&cells&&wanted&&res);
    array<int,4> a;map<array<int,4>,int> tid;Vec degree;while(toks>>a[0]>>a[1]>>a[2]>>a[3]){tid[a]=degree.size();degree.push_back(a[0]);}
    auto token=[&](int d,T z){sort(z.begin(),z.end());return tid.at({d,z[0],z[1],z[2]});};
    array<set<T>,512> choices,oriented;array<uint8_t,16> c;
    while(cells.read(reinterpret_cast<char*>(c.data()),16)){int D[4]{};for(int m=0;m<16;m++)for(int j=0;j<4;j++)if(m>>j&1)D[j]+=c[m];
        int n15=count(D,D+4,15),n14=count(D,D+4,14);if(*min_element(D,D+4)!=8||mode==4&&n15&&n15+n14>1||mode==3&&n15+n14>1||mode==2&&n15||mode==1&&n15>1)continue;
        bool ok=true;int marks[4][4]{},tt[4]{};
        for(int i=0;i<4;i++){T t;int n=0,h=2*c[0];for(int j=0;j<4;j++)if(i!=j){h+=c[1<<j];int p=(1<<i)|(1<<j),co=0;for(int m=0;m<16;m++)if((m&p)==p)co+=c[m];if(D[i]+D[j]<max(19,16+co))ok=false;
            marks[i][j]=t[n++]=c[p]+4*c[15^(1<<j)];}if(h>60)ok=false;tt[i]=token(D[i],t);}
        if(!ok)continue;array<int,4> p{0,1,2,3};do{int x=p[3];if(D[x]!=8)continue;T typ,other;for(int j=0;j<3;j++){int v=p[j];typ[j]=marks[x][v];other[j]=8*tt[v]+marks[v][x];}
            choices[pack(typ)].insert(other);
            T tagged;for(int j=0;j<3;j++){int y=p[j],w=(D[y]*8+marks[y][x]);for(int h=0;h<3;h++)if(h!=j)w=8*w+marks[y][p[h]];tagged[j]=w;}
            oriented[pack(typ)].insert(tagged);}while(next_permutation(p.begin(),p.end()));
    }
    auto weight=[](const Vec& k){int w=3*int(k.size()*k.size());for(int i=0;i<int(k.size());i++)for(int j=0;j<i;j++){int z=popcount(unsigned(k[i]&k[j]));w+=(z==0?6:z==2?-2:0);}return w;};
    array<int,16> maxW{};vector<Vec> lowLinks;vector<Link> highLinks;vector<Role> donor;map<pair<int,int>,Vec> candidates;
    for(string row;getline(all,row);){istringstream in(row);int d;in>>d;Vec k(d);int m=0;for(int& r:k){in>>r;m|=r;}if(d==8)lowLinks.push_back(k);
        int span=bit_width(unsigned(m));if(d>=8&&d<=15&&span<V)maxW[d]=max(maxW[d],weight(k));if(d<11||d>15||span>=V)continue;int id=highLinks.size();highLinks.push_back({k,d});
        vector<Vec> edges(span),ts(span);
        for(int e:k){Vec labs=verts(e);T tags;for(int i=0;i<3;i++){int b=1<<labs[i],k0=0;for(int z:k)if(z!=e)k0+=int((e&z)==b)+4*int((e&z)==(e^b));tags[i]=k0;}
            int t=token(d,tags);for(int j=0;j<3;j++){edges[labs[j]].push_back(e^(1<<labs[j]));ts[labs[j]].push_back(8*t+tags[j]);}}
        for(int x=0;x<span;x++){int g=shape(edges[x]);set<int> poss(ts[x].begin(),ts[x].end());for(int t:poss)candidates[{g,t}].push_back(donor.size());
            donor.push_back({id,x,move(edges[x]),move(ts[x])});}
    }
    // Columns for a vertex store its grade, the eight conditional token codes and one
    // marked common-graph signature for every neighboring slot of the low link.
    using Option=array<int,35>;int zeros=0,open=0,undone=0,processed=0;
    for(string line;getline(wanted,line);){istringstream in(line);int id,status;in>>id>>status>>core;if(status==0||exhausted.count(id))continue;
        const auto& k=lowLinks[id];int span=0;array<int,8> typ{};array<T,8> face{};array<Vec,17> flags,edges;
        array<int,17> near{};vector<vector<T>> rowOptions(8);
        for(int i=0;i<8;i++){int e=k[i];auto labs=verts(e);T marks;for(int j=0;j<3;j++){int y=labs[j],b=1<<y,tag=0;for(int r:k)if(r!=e)tag+=int((r&e)==b)+4*int((r&e)==(e^b));
            face[i][j]=y;flags[y].push_back(i);edges[y].push_back(e^b);near[y]|=e^b;span=max(span,y+1);marks[j]=tag;}
            typ[i]=pack(marks);auto& opts=choices[typ[i]];rowOptions[i].assign(opts.begin(),opts.end());}
        array<vector<Option>,17> opts;map<Vec,int> intern;bool feasible=true;
        for(int y=0;y<span&&feasible;y++){const auto& source=edges[y];const auto& f=flags[y];int g=shape(source);
            vector<set<int>> allowed;Vec selected;bool init=false;
            for(int i:f){int slot=find(face[i].begin(),face[i].end(),y)-face[i].begin();set<int> ts;
                for(auto& p:rowOptions[i])ts.insert(p[slot]);allowed.push_back(ts);Vec tmp;for(int t:ts){auto it=candidates.find({g,t});
                    if(it!=candidates.end())tmp.insert(tmp.end(),it->second.begin(),it->second.end());}
                sort(tmp.begin(),tmp.end());tmp.erase(unique(tmp.begin(),tmp.end()),tmp.end());
                if(!init||tmp.size()<selected.size()){selected=move(tmp);init=true;}}
            map<Option,int> unique;Vec labels=verts(near[y]);array<int,17> adj{};for(int e:source){auto z=verts(e);adj[z[0]]|=1<<z[1];adj[z[1]]|=1<<z[0];}
            sort(labels.begin(),labels.end(),[&](int a,int b){return popcount(unsigned(adj[a]))>popcount(unsigned(adj[b]));});
            for(int n:selected){auto& role=donor[n];auto& star=highLinks[role.ix];int target=0;array<int,17> av{};map<int,int> et;
                for(int i=0;i<int(role.edges.size());i++){int e=role.edges[i];auto z=verts(e);target|=e;av[z[0]]|=1<<z[1];av[z[1]]|=1<<z[0];et[e]=role.token[i];}
                array<int,17> maplet{};maplet.fill(-1);auto embed=[&](auto&& self,int at,int free)->void{
                    if(at<int(labels.size())){int z=labels[at];for(int w:verts(free))if(popcount(unsigned(adj[z]))==popcount(unsigned(av[w]))){
                        bool ok=true;for(int j=0;j<at;j++){int v=labels[j];if((adj[z]>>v&1)!=(av[w]>>maplet[v]&1))ok=false;}if(!ok)continue;
                        maplet[z]=w;self(self,at+1,free^(1<<w));maplet[z]=-1;
                    }return;}
                    Option value{};value[0]=star.d;
                    for(int i=0;i<int(source.size());i++){auto n=verts(source[i]);int code=et.at((1<<maplet[n[0]])|(1<<maplet[n[1]]));
                        if(!allowed[i].count(code))return;value[1+f[i]]=code;
                        const int ai=f[i],R=(1<<role.x)|(1<<maplet[n[0]])|(1<<maplet[n[1]]);
                        auto tag=[&](int at){int m=1<<at,v=0;for(int e:star.k)if(e!=R)v+=int((e&R)==m)+4*int((e&R)==(R^m));return v;};
                        int w=star.d*8+tag(role.x);for(int z:face[ai])if(z!=y)w=w*8+tag(maplet[z]);value[26+ai]=w;}
                    int extra=(core>>y&1)?(core&~near[y]&~(1<<y)):0;
                    auto extendCore=[&](auto&& go,int todo,int unused)->void{
                        if(todo){int b=todo&-todo,j=countr_zero(unsigned(b));bool padded=false;int span=0;for(int e:star.k)span=max(span,int(bit_width(unsigned(e))));
                            for(int h:verts(unused)){if(h>=span&&padded)continue;if(h>=span)padded=true;
                                maplet[j]=h;go(go,todo^b,unused^(1<<h));maplet[j]=-1;}
                            return;}
                    int partners=near[y]|((core>>y&1)?(core&~(1<<y)):0);
                    for(int z:verts(partners)){
                        int known=near[y]&near[z],atZ=maplet[z];
                        if((core>>y&1)&&(core>>z&1))known|=core&~((1<<y)|(1<<z));array<int,17> color{};color[role.x]=18;
                        for(int t:verts(known))color[maplet[t]]=1+t;
                        Vec graph,word;for(int r:star.k)if(r>>atZ&1)graph.push_back(r^(1<<atZ));
                        // Compare complete pair-graph component sizes and all pairwise colors of its edges.
                        vector<Vec> parts;int un=0;array<int,17> adj{};for(int e:graph){auto v=verts(e);adj[v[0]]|=1<<v[1];adj[v[1]]|=1<<v[0];un|=e;}
                        while(un){int seed=un&-un,front=seed,comp=0;while(front){comp|=front;int nx=0;for(int i:verts(front))nx|=adj[i];front=nx&~comp;}un&=~comp;
                            int starts=0;for(int i:verts(comp)){assert(popcount(unsigned(adj[i]))<=2);if(popcount(unsigned(adj[i]))==1)starts|=1<<i;}
                            bool cycle=!starts;if(cycle)starts=comp;Vec best;
                            for(int i:verts(starts))for(int j:verts(adj[i])){Vec path{int(cycle),int(popcount(unsigned(comp))),color[i]};int last=i,at=j;
                                while(at!=i){path.push_back(color[at]);int rest=adj[at]&~(1<<last);if(!rest)break;int next=countr_zero(unsigned(rest));last=at;at=next;}
                                if(best.empty()||path<best)best=path;}parts.push_back(best);}
                        sort(parts.begin(),parts.end());for(auto& c:parts){word.push_back(-1);word.insert(word.end(),c.begin(),c.end());}
                        auto [it,added]=intern.emplace(word,intern.size()+1);value[9+z]=it->second;
                    }
                    auto& best=unique[value];best=max(best,weight(star.k));
                    };int unused=((1<<(V-1))-1)&~(target|(1<<role.x));extendCore(extendCore,extra,unused);
                };embed(embed,0,target);
            }
            for(auto& [t,w]:unique){auto opt=t;opt[34]=w;opts[y].push_back(opt);}if(opts[y].empty())feasible=false;
        }
        using Dom=array<Vec,17>;Dom dom;for(int y=0;y<span;y++)for(int i=0;i<int(opts[y].size());i++)dom[y].push_back(i);
        int nodes=0;auto solve=[&](auto&& self,Dom active)->int{
            if(++nodes>50000)return 2;bool changed=true;
            while(changed){changed=false;
                for(int i=0;i<8;i++){auto ys=face[i];array<set<int>,3> can,support;
                    for(int j=0;j<3;j++)for(int n:active[ys[j]])can[j].insert(opts[ys[j]][n][1+i]);
                    for(auto t:rowOptions[i])if(can[0].count(t[0])&&can[1].count(t[1])&&can[2].count(t[2]))for(int j=0;j<3;j++)support[j].insert(t[j]);
                    for(int j=0;j<3;j++){int y=ys[j];auto& pool=active[y];auto end=remove_if(pool.begin(),pool.end(),[&](int n){return !support[j].count(opts[y][n][1+i]);});
                        if(end!=pool.end()){pool.erase(end,pool.end());changed=true;}if(pool.empty())return 0;}}
                for(int i=0;i<8;i++){auto ys=face[i];array<set<int>,3> can,support;
                    for(int j=0;j<3;j++)for(int n:active[ys[j]])can[j].insert(opts[ys[j]][n][26+i]);
                    for(auto t:oriented[typ[i]])if(can[0].count(t[0])&&can[1].count(t[1])&&can[2].count(t[2]))for(int j=0;j<3;j++)support[j].insert(t[j]);
                    for(int j=0;j<3;j++){int y=ys[j];auto& pool=active[y];auto end=remove_if(pool.begin(),pool.end(),[&](int n){return !support[j].count(opts[y][n][26+i]);});
                        if(end!=pool.end()){pool.erase(end,pool.end());changed=true;}if(pool.empty())return 0;}}
                for(int y=0;y<span;y++)for(int z:verts(near[y]|((core>>y&1)?(core&~(1<<y)):0))){set<int> can;for(int idx:active[z])can.insert(opts[z][idx][9+y]);
                    auto& pool=active[y];auto end=remove_if(pool.begin(),pool.end(),[&](int n){return !can.count(opts[y][n][9+z]);});
                    if(end!=pool.end()){pool.erase(end,pool.end());changed=true;}if(pool.empty())return 0;}
                int lo=8+8*(V-1-span),hi=8+15*(V-1-span);for(int y=0;y<span;y++){int l=16,h=0;for(int n:active[y]){l=min(l,opts[y][n][0]);h=max(h,opts[y][n][0]);}lo+=l;hi+=h;}
                if(lo>220||hi<220)return 0;
            }
            array<array<int,16>,17> ws{};for(int y=0;y<V-1;y++){if(y>=span){ws[y]=maxW;continue;}
                for(int i:active[y]){auto& opt=opts[y][i];ws[y][opt[0]]=max(ws[y][opt[0]],opt[34]);}}
            const int deficit=15*(V-1)+8-220,bad=-100000;
            array<array<int,65>,7> dp,next;for(auto& r:dp)r.fill(bad);dp[0][0]=weight(k);
            for(int y=0;y<V-1;y++){for(auto& r:next)r.fill(bad);for(int d=8;d<=15;d++)if(ws[y][d])
                    for(int h=0;h+(d==15)<=4;h++)for(int j=0;j+15-d<=deficit;j++)if(dp[h][j]!=bad)
                        next[h+(d==15)][j+15-d]=max(next[h+(d==15)][j+15-d],dp[h][j]+ws[y][d]);dp=next;}
            bool enough=false;for(int h=1;h<=4;h++)if(dp[h][deficit]>=12216)enough=true;if(!enough)return 0;
            int picked=-1;for(int j=0;j<span;j++)if(active[j].size()>1&&(picked<0||active[j].size()<active[picked].size()))picked=j;
            if(picked<0)return 1;auto choices=active[picked];for(int i:choices){active[picked]={i};int r=self(self,active);if(r)return r;}return 0;
        };int answer=feasible?solve(solve,dom):0;zeros+=answer==0;open+=answer==1;undone+=answer==2;
        res<<id<<" "<<core<<" "<<answer<<" "<<nodes<<"\n";res.flush();if(!answer)exhausted.insert(id);processed++;
        if(processed%20==0)cout<<processed<<" zero "<<zeros<<" local "<<open<<" quota "<<undone<<endl;
    }cout<<"total "<<processed<<" zero "<<zeros<<" local "<<open<<" quota "<<undone<<endl;
}
