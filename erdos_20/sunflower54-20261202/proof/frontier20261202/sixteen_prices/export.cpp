// Every candidate for the complete link at y has an x-anchored embedding of all shared rows.
// Compare the marked y,z common graph from its two endpoint stars, simultaneously for all pairs.
#include <algorithm>
#include <numeric>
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
int main(int argc,char**argv){assert(argc==8);int V=stoi(argv[1]),mode=stoi(argv[2]);assert(V==18&&mode==19);ifstream toks(argv[3]),all(argv[4]),cells(argv[5],ios::binary),wanted(argv[6]);ofstream res(argv[7]);assert(toks&&all&&cells&&wanted&&res);
    array<int,4> a;map<array<int,4>,int> tid;Vec degree,score;while(toks>>a[0]>>a[1]>>a[2]>>a[3]){tid[a]=degree.size();degree.push_back(a[0]);int rep=0,dbl=0;for(int i=1;i<4;i++){rep+=a[i]/4;dbl+=a[i]%4;}score.push_back(3*(2*a[0]-1-rep-dbl)-rep);}
    auto token=[&](int d,T z){sort(z.begin(),z.end());return tid.at({d,z[0],z[1],z[2]});};
    array<set<T>,512> choices,oriented;map<pair<int,int>,int> joint;array<uint8_t,16> c;
    while(cells.read(reinterpret_cast<char*>(c.data()),16)){int D[4]{};for(int m=0;m<16;m++)for(int j=0;j<4;j++)if(m>>j&1)D[j]+=c[m];
        if(*min_element(D,D+4)<8||count(D,D+4,16)!=1||c[0]>19)continue;
        bool ok=true;int marks[4][4]{},tt[4]{};
        for(int i=0;i<4;i++){T t;int n=0,h=2*c[0];for(int j=0;j<4;j++)if(i!=j){h+=c[1<<j];int p=(1<<i)|(1<<j),co=0;for(int m=0;m<16;m++)if((m&p)==p)co+=c[m];if(D[i]+D[j]<max(19,16+co))ok=false;
            marks[i][j]=t[n++]=c[p]+4*c[15^(1<<j)];}if(h>59)ok=false;tt[i]=token(D[i],t);}
        if(!ok)continue;array<int,4> p{0,1,2,3};do{int x=p[3];if(D[x]!=16)continue;T typ,other;for(int j=0;j<3;j++){int v=p[j];typ[j]=marks[x][v];other[j]=8*tt[v]+marks[v][x];}
            choices[pack(typ)].insert(other);
            T tagged;for(int j=0;j<3;j++){int y=p[j],w=(D[y]*8+marks[y][x]);for(int h=0;h<3;h++)if(h!=j)w=8*w+marks[y][p[h]];int u=0,v=0;for(int h=0;h<3;h++)if(h!=j){if(!u)u=1<<p[h];else v=1<<p[h];}
                int m=1<<y,f=0;for(int mask:{m,m|u,m|v,m|u|v})f=32*f+c[mask];
                auto it=joint.emplace(make_pair(w,f),joint.size()+1).first;tagged[j]=it->second;}
            oriented[pack(typ)].insert(tagged);}while(next_permutation(p.begin(),p.end()));
    }
    auto weight=[](const Vec& k){int w=3*int(k.size()*k.size());for(int i=0;i<int(k.size());i++)for(int j=0;j<i;j++){int z=popcount(unsigned(k[i]&k[j]));w+=(z==0?6:z==2?-2:0);}return w;};
    array<int,16> maxW{};map<Vec,int> phys;vector<int> physicalWeight;
    {ifstream file("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261120_push/next/all_links.txt");assert(file);for(string line;getline(file,line);){istringstream in(line);int d;in>>d;Vec k(d);for(auto& r:k)in>>r;sort(k.begin(),k.end());int i=physicalWeight.size();phys[k]=i;physicalWeight.push_back(weight(k));}}
    map<Vec,int> allowed;{ifstream f("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261202/sixteen/domain55.txt");assert(f);int d,m;while(f>>d>>m){Vec k(d);for(auto& r:k)f>>r;allowed[k]=m;}}
        vector<int> physicalId;vector<Vec> lowLinks;vector<Link> highLinks;vector<Role> donor;map<pair<int,int>,Vec> candidates;
    for(string row;getline(all,row);){istringstream in(row);int d;in>>d;Vec k(d);int m=0;for(int& r:k){in>>r;m|=r;}if(d==16)lowLinks.push_back(k);
        int span=bit_width(unsigned(m));if(d>=7&&d<=15&&span<V)maxW[d]=max(maxW[d],weight(k));if(d<8||d>15||span>=V)continue;auto sorted=k;sort(sorted.begin(),sorted.end());if(!allowed.at(sorted))continue;int id=highLinks.size();highLinks.push_back({k,d});physicalId.push_back(d>=11?phys.at(sorted):-1);
        vector<Vec> edges(span),ts(span);
        for(int e:k){Vec labs=verts(e);T tags;for(int i=0;i<3;i++){int b=1<<labs[i],k0=0;for(int z:k)if(z!=e)k0+=int((e&z)==b)+4*int((e&z)==(e^b));tags[i]=k0;}
            int t=token(d,tags);for(int j=0;j<3;j++){edges[labs[j]].push_back(e^(1<<labs[j]));ts[labs[j]].push_back(8*t+tags[j]);}}
        for(int x=0;x<span;x++)if(allowed.at(sorted)>>x&1){int g=shape(edges[x]);set<int> poss(ts[x].begin(),ts[x].end());for(int t:poss)candidates[{g,t}].push_back(donor.size());
            donor.push_back({id,x,move(edges[x]),move(ts[x])});}
    }
    // Columns for a vertex store its grade, the eight conditional token codes and one
    // marked common-graph signature for every neighboring slot of the low link.
    using Option=array<int,51>;int zeros=0,open=0,undone=0,processed=0;
    for(string line;getline(wanted,line);){istringstream in(line);int id,status;in>>id>>status;if(status==0)continue;
        const auto& k=lowLinks[id];int span=0;array<int,16> typ{};array<T,16> face{};array<Vec,17> flags,edges;
        array<int,17> near{};vector<vector<T>> rowOptions(16);
        for(int i=0;i<16;i++){int e=k[i];auto labs=verts(e);T marks;for(int j=0;j<3;j++){int y=labs[j],b=1<<y,tag=0;for(int r:k)if(r!=e)tag+=int((r&e)==b)+4*int((r&e)==(e^b));
            face[i][j]=y;flags[y].push_back(i);edges[y].push_back(e^b);near[y]|=e^b;span=max(span,y+1);marks[j]=tag;}
            typ[i]=pack(marks);auto& opts=choices[typ[i]];rowOptions[i].assign(opts.begin(),opts.end());}
        array<vector<Option>,17> opts;array<vector<Vec>,17> origins;array<vector<int>,17> donate;map<Vec,int> intern;bool feasible=true;
        for(int y=0;y<span&&feasible;y++){const auto& source=edges[y];const auto& f=flags[y];int g=shape(source);
            vector<set<int>> allowed;Vec selected;bool init=false;
            for(int i:f){int slot=find(face[i].begin(),face[i].end(),y)-face[i].begin();set<int> ts;
                for(auto& p:rowOptions[i])ts.insert(p[slot]);allowed.push_back(ts);Vec tmp;for(int t:ts){auto it=candidates.find({g,t});
                    if(it!=candidates.end())tmp.insert(tmp.end(),it->second.begin(),it->second.end());}
                sort(tmp.begin(),tmp.end());tmp.erase(unique(tmp.begin(),tmp.end()),tmp.end());
                if(!init||tmp.size()<selected.size()){selected=move(tmp);init=true;}}
            map<Option,int> unique;map<Option,Vec> origin;map<Option,int> charge;Vec labels=verts(near[y]);array<int,17> adj{};for(int e:source){auto z=verts(e);adj[z[0]]|=1<<z[1];adj[z[1]]|=1<<z[0];}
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
                        int w=star.d*8+tag(role.x);for(int z:face[ai])if(z!=y)w=w*8+tag(maplet[z]);int u=-1,v=-1;for(int x:face[ai])if(x!=y){if(u<0)u=maplet[x];else v=maplet[x];}
                        array<int,4> cnt{};for(int z:star.k)if(!(z>>role.x&1))++cnt[((z>>u)&1)+2*((z>>v)&1)];
                        int packed=0;for(int c:cnt)packed=32*packed+c;auto jt=joint.find({w,packed});if(jt==joint.end())return;value[34+ai]=jt->second;}
                    for(int z:labels){
                        int known=near[y]&near[z],atZ=maplet[z];array<int,17> color{};color[role.x]=18;
                        for(int t:verts(known))color[maplet[t]]=1+t;
                        Vec graph,word;for(int r:star.k)if(r>>atZ&1)graph.push_back(r^(1<<atZ));
                        // Compare complete pair-graph component sizes and all pairwise colors of its edges.
                        array<Vec,17> nb;int used=0;for(int e:graph){auto vs=verts(e);nb[vs[0]].push_back(vs[1]);nb[vs[1]].push_back(vs[0]);used|=e;}
                        vector<Vec> parts;while(used){int u=countr_zero(unsigned(used)),component=1<<u;
                            for(int prev=0;prev!=component;){prev=component;for(int j:verts(component))for(int v:nb[j])component|=1<<v;}
                            bool cycle=true;for(int j:verts(component)){assert(nb[j].size()<=2);if(nb[j].size()==1)cycle=false;}
                            Vec best;for(int a:verts(component))if(cycle||nb[a].size()==1)for(int next:nb[a]){
                                Vec trace{int(cycle),color[a]};int prev=a,b=next;
                                while(b!=a){trace.push_back(color[b]);if(nb[b].size()==1)break;int c=nb[b][0]+nb[b][1]-prev;prev=b;b=c;}
                                if(best.empty()||trace<best)best=move(trace);
                            }assert(!best.empty());parts.push_back(move(best));used^=component;}
                        sort(parts.begin(),parts.end());for(auto& v:parts){word.push_back(-1);word.insert(word.end(),v.begin(),v.end());}
                        auto [it,added]=intern.emplace(word,intern.size()+1);value[17+z]=it->second;
                    }
                    auto& best=unique[value];best=max(best,weight(star.k));if(physicalId[role.ix]>=0)origin[value].push_back(32*physicalId[role.ix]+role.x);
                    int front=0;for(int t:star.k)if(t>>role.x&1){front+=3*star.d;for(int r:star.k){int b=popcount(unsigned(r&t));front+=(b==0?3:b==2?-1:0);}}
                    assert(!charge.count(value)||charge[value]==front);charge[value]=front;
                };embed(embed,0,target);
            }
            for(auto& [t,w]:unique){auto opt=t;opt[50]=w;opts[y].push_back(opt);auto& o=origin[t];sort(o.begin(),o.end());o.erase(std::unique(o.begin(),o.end()),o.end());origins[y].push_back(move(o));donate[y].push_back(charge[t]);}if(opts[y].empty())feasible=false;
        }
        using Dom=array<Vec,17>;Dom dom;for(int y=0;y<span;y++)for(int i=0;i<int(opts[y].size());i++)dom[y].push_back(i);
        int nodes=0;auto solve=[&](auto&& self,Dom active)->int{
            ++nodes;bool changed=true;
            while(changed){changed=false;
                for(int i=0;i<16;i++){auto ys=face[i];array<set<int>,3> can,support;
                    for(int j=0;j<3;j++)for(int n:active[ys[j]])can[j].insert(opts[ys[j]][n][1+i]);
                    for(auto t:rowOptions[i])if(can[0].count(t[0])&&can[1].count(t[1])&&can[2].count(t[2]))for(int j=0;j<3;j++)support[j].insert(t[j]);
                    for(int j=0;j<3;j++){int y=ys[j];auto& pool=active[y];auto end=remove_if(pool.begin(),pool.end(),[&](int n){return !support[j].count(opts[y][n][1+i]);});
                        if(end!=pool.end()){pool.erase(end,pool.end());changed=true;}if(pool.empty())return 0;}}
                for(int i=0;i<16;i++){auto ys=face[i];array<set<int>,3> can,support;
                    for(int j=0;j<3;j++)for(int n:active[ys[j]])can[j].insert(opts[ys[j]][n][34+i]);
                    for(auto t:oriented[typ[i]])if(can[0].count(t[0])&&can[1].count(t[1])&&can[2].count(t[2]))for(int j=0;j<3;j++)support[j].insert(t[j]);
                    for(int j=0;j<3;j++){int y=ys[j];auto& pool=active[y];auto end=remove_if(pool.begin(),pool.end(),[&](int n){return !support[j].count(opts[y][n][34+i]);});
                        if(end!=pool.end()){pool.erase(end,pool.end());changed=true;}if(pool.empty())return 0;}}
                for(int y=0;y<span;y++)for(int z:verts(near[y])){set<int> can;for(int idx:active[z])can.insert(opts[z][idx][17+y]);
                    auto& pool=active[y];auto end=remove_if(pool.begin(),pool.end(),[&](int n){return !can.count(opts[y][n][17+z]);});
                    if(end!=pool.end()){pool.erase(end,pool.end());changed=true;}if(pool.empty())return 0;}
                int lo=16+8*(V-1-span),hi=16+15*(V-1-span);for(int y=0;y<span;y++){int l=16,h=0;for(int n:active[y]){l=min(l,opts[y][n][0]);h=max(h,opts[y][n][0]);}lo+=l;hi+=h;}
                if(lo>220||hi<220)return 0;
            }
            constexpr int modes=9;int alpha[modes]={1,0,1,1,4,2,1,2,4},beta[modes]={0,1,1,4,1,3,-1,-1,-3};
            array<array<array<int,16>,17>,modes> thresholds{};bool priceCut=false;
            for(int m=0;m<modes;m++){int aa=alpha[m],bb=beta[m];array<array<int,16>,17> mx{};for(auto& u:mx)u.fill(-1000000);
                for(int y=0;y<V-1;y++)if(y>=span){for(int d=8;d<=15;d++)if(maxW[d])mx[y][d]=aa*maxW[d];}
                    else for(int i:active[y]){auto& t=opts[y][i];mx[y][t[0]]=max(mx[y][t[0]],aa*t[50]+bb*donate[y][i]);}
                const int limit=15*(V-1)-(220-16);
                for(int miss=0;miss<span;miss++){
                    array<int,64> dp,nxt;dp.fill(-1000000);dp[0]=0;
                    for(int y=0;y<V-1;y++)if(y!=miss){nxt.fill(-1000000);
                        for(int d=8;d<=15;d++)if(mx[y][d]>=0)for(int j=0;j+15-d<=limit;j++)if(dp[j]>=0)
                            nxt[j+15-d]=max(nxt[j+15-d],dp[j]+mx[y][d]);dp=nxt;}
                    for(int d=8;d<=15;d++){int other=dp[limit-15+d];thresholds[m][miss][d]=222*(55*aa+16*bb)+18*min(aa,aa+bb)-(aa+bb)*weight(k)-other;}
                    auto& pool=active[miss];auto end=remove_if(pool.begin(),pool.end(),[&](int z){auto& t=opts[miss][z];return aa*t[50]+bb*donate[miss][z]<thresholds[m][miss][t[0]];});
                    if(end!=pool.end()){pool.erase(end,pool.end());priceCut=true;}if(pool.empty())return 0;
                }
            }
            if(priceCut)return self(self,active);
            ofstream out("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261202/sixteen_prices/domain_"+to_string(id)+".txt");assert(out);
            out<<id<<" "<<span<<" "<<weight(k);for(int t:k){int z=0,b=0;for(int r:k){int n=popcount(unsigned(r&t));z+=n==0;b+=n==2;}out<<" "<<3*(16+z)-b;}out<<"\n";
            for(int y=0;y<17;y++){
                set<array<int,18>> rows;
                if(y<span){for(int n:active[y]){auto t=opts[y][n];array<int,18> z{};z[0]=t[0];z[1]=t[50];for(int i:flags[y])z[2+i]=score.at(t[1+i]/8);assert(accumulate(z.begin()+2,z.end(),0)==donate[y][n]);rows.insert(z);}}
                else for(int d=8;d<=15;d++){array<int,18> z{};z[0]=d;z[1]=maxW[d];rows.insert(z);}
                out<<"site "<<y<<" "<<rows.size()<<"\n";for(auto& r:rows){for(auto v:r)out<<v<<" ";out<<"\n";}
            }
            ofstream pairout("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261202/sixteen_prices/compat_"+to_string(id)+".txt");assert(pairout);
            for(int a=0;a<16;a++){
                auto ys=face[a];map<int,int> grade;
                for(int j=0;j<3;j++)for(int n:active[ys[j]])grade[opts[ys[j]][n][34+a]]=opts[ys[j]][n][0];
                set<T> tuple;
                for(auto t:oriented[typ[a]])if(grade.count(t[0])&&grade.count(t[1])&&grade.count(t[2]))tuple.insert({grade[t[0]],grade[t[1]],grade[t[2]]});
                pairout<<"row "<<ys[0]<<" "<<ys[1]<<" "<<ys[2]<<" "<<tuple.size()<<"\n";for(auto t:tuple)pairout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";
            }
            for(int y=0;y<span;y++)for(int z:verts(near[y]))if(z>y){map<int,set<int>> left,right;set<pair<int,int>> valid;
                for(int n:active[y])left[opts[y][n][17+z]].insert(opts[y][n][0]);for(int n:active[z])right[opts[z][n][17+y]].insert(opts[z][n][0]);
                for(auto&[k,dl]:left)if(right.count(k))for(int a:dl)for(int b:right[k])valid.insert({a,b});
                pairout<<"pair "<<y<<" "<<z<<" "<<valid.size()<<"\n";for(auto[a,b]:valid)pairout<<a<<" "<<b<<"\n";}
            return 1;
        };int answer=feasible?solve(solve,dom):0;if(!answer){ofstream o("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261202/sixteen_prices/domain_"+to_string(id)+".txt");o<<"excluded "<<id<<endl;}zeros+=answer==0;open+=answer==1;undone+=answer==2;
        res<<id<<" "<<answer<<" "<<nodes<<"\n";res.flush();cout<<"root "<<id<<" status "<<answer<<" nodes "<<nodes<<endl;processed++;
        if(processed%20==0)cout<<processed<<" zero "<<zeros<<" local "<<open<<" quota "<<undone<<endl;
    }cout<<"total "<<processed<<" zero "<<zeros<<" local "<<open<<" quota "<<undone<<endl;
}
