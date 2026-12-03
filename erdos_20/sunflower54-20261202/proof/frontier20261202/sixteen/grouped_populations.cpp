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
using namespace std;using Grade=array<int,10>;
#include "assignment_bounds.hpp"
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
int main(int argc,char**argv){assert(argc==8);int V=stoi(argv[1]),mode=stoi(argv[2]);assert(V==18&&(mode==18||mode==19));ifstream toks(argv[3]),all(argv[4]),cells(argv[5],ios::binary),wanted(argv[6]);ofstream res(argv[7]);assert(toks&&all&&cells&&wanted&&res);
    array<int,4> a;map<array<int,4>,int> tid;Vec degree;while(toks>>a[0]>>a[1]>>a[2]>>a[3]){tid[a]=degree.size();degree.push_back(a[0]);}
    auto token=[&](int d,T z){sort(z.begin(),z.end());return tid.at({d,z[0],z[1],z[2]});};
    array<set<T>,512> choices,oriented;map<pair<int,int>,int> joint;array<uint8_t,16> c;
    while(cells.read(reinterpret_cast<char*>(c.data()),16)){int D[4]{};for(int m=0;m<16;m++)for(int j=0;j<4;j++)if(m>>j&1)D[j]+=c[m];
        if(*min_element(D,D+4)<7||count(D,D+4,16)!=1||c[0]>mode)continue;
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
        int span=bit_width(unsigned(m));if(d>=7&&d<=15&&span<V)maxW[d]=max(maxW[d],weight(k));if(d<7||d>15||span>=V)continue;auto sorted=k;sort(sorted.begin(),sorted.end());if(!allowed.at(sorted))continue;int id=highLinks.size();highLinks.push_back({k,d});physicalId.push_back(d>=11?phys.at(sorted):-1);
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
        int nodes=0;set<Grade> survivors;auto solve=[&](auto&& self,Dom active,vector<Grade> pops)->int{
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
                int lo=16+7*(V-1-span),hi=16+15*(V-1-span);for(int y=0;y<span;y++){int l=16,h=0;for(int n:active[y]){l=min(l,opts[y][n][0]);h=max(h,opts[y][n][0]);}lo+=l;hi+=h;}
                if(lo>220||hi<220)return 0;
            }
            constexpr int modes=9;int aa[modes]={1,0,1,1,4,2,1,2,3},bb[modes]={0,1,1,4,1,3,-1,-1,-2};bool changedPrice=false;
            for(int m=0;m<modes;m++){
                int A=aa[m],B=bb[m],Wmin=(mode==18?12312:12228),Pmin=(mode==18?3648:3552),target=B>=0?Wmin*A+Pmin*B:Wmin*(A+B)-8658*B;
                int mx[19][10];for(auto& a:mx)fill(a,a+10,-100000);mx[17][9]=(A+B)*weight(k);
                for(int y=0;y<17;y++)if(y>=span){for(int d=7;d<=15;d++)if(maxW[d])mx[y][d-7]=A*maxW[d];}
                    else for(int n:active[y]){auto& t=opts[y][n];int& w=mx[y][t[0]-7];w=max(w,A*t[50]+B*donate[y][n]);}
                int rest[19][10];for(auto& r:rest)fill(r,r+10,-1000000);vector<Grade> remain;
                for(auto& pop:pops){AssignmentBounds assignment(vector<int>(18,1),pop,mx);if(assignment.optimum<target)continue;remain.push_back(pop);
                    for(int y=0;y<span;y++)for(int d=1;d<9;d++)if(pop[d])rest[y][d]=max(rest[y][d],assignment.rest[y][d]);}
                if(remain.empty())return 0;if(remain.size()!=pops.size())changedPrice=true;pops.swap(remain);
                for(int y=0;y<span;y++){
                    auto& pool=active[y];auto e=remove_if(pool.begin(),pool.end(),[&](int n){auto& t=opts[y][n];return rest[y][t[0]-7]+A*t[50]+B*donate[y][n]<target;});
                    if(e!=pool.end()){pool.erase(e,pool.end());changedPrice=true;}if(pool.empty())return 0;
                }
            }
            if(changedPrice)return self(self,move(active),move(pops));
            if(pops.size()==1){survivors.insert(pops[0]);return 1;}
            int bestD=-1,best=-1;for(int d=1;d<9;d++){int n=0;for(auto& h:pops)n+=bool(h[d]);int score=min(n,int(pops.size())-n);if(score>best){bestD=d;best=score;}}
            vector<Grade> left,right;if(best>0){for(auto& h:pops)(h[bestD]?left:right).push_back(h);}else{
                int dmax=1,width=-1;for(int d=1;d<9;d++){auto m=minmax_element(pops.begin(),pops.end(),[&](auto& a,auto& b){return a[d]<b[d];});int w=(*m.second)[d]-(*m.first)[d];if(w>width){width=w;dmax=d;}}
                sort(pops.begin(),pops.end(),[&](auto& a,auto& b){return a[dmax]!=b[dmax]?a[dmax]<b[dmax]:a<b;});int z=pops.size()/2;left.assign(pops.begin(),pops.begin()+z);right.assign(pops.begin()+z,pops.end());}
            int hit=0;for(auto& group:{&left,&right}){bool ok=true;Dom sub=active;array<int,10> can{};for(auto& h:*group)for(int d=1;d<9;d++)can[d]|=h[d]>0;
                for(int y=0;y<span;y++){auto& optsY=sub[y];erase_if(optsY,[&](int n){return !can[opts[y][n][0]-7];});ok&=!optsY.empty();}if(ok)hit+=self(self,move(sub),move(*group));}return hit;
        };
        ifstream profiles("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261202/sixteen/grouped_input_"+to_string(mode)+"_"+to_string(id)+".txt");assert(profiles);ofstream tested("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261202/sixteen/grouped_output_"+to_string(mode)+"_"+to_string(id)+".txt");assert(tested);vector<Grade> allH;Grade h;
        while(profiles>>h[0]){assert(h[0]==0);for(int d=1;d<10;d++)assert(profiles>>h[d]);allH.push_back(h);}auto rank=[](const Grade& h){int mask=0;for(int d=1;d<9;d++)if(h[d])mask|=1<<d;return mask;};
        sort(allH.begin(),allH.end(),[&](auto& a,auto& b){return rank(a)!=rank(b)?rank(a)<rank(b):a<b;});int at=0;
        while(at<int(allH.size())){int end=min(at+96,int(allH.size()));vector<Grade> group(allH.begin()+at,allH.begin()+end);array<bool,10> use{};
            for(auto& h:group)for(int j=0;j<10;j++)use[j]|=h[j]>0;Dom start=dom;bool ok=feasible;
            for(int y=0;y<span;y++){auto& r=start[y];erase_if(r,[&](int n){return !use[opts[y][n][0]-7];});ok&=!r.empty();}if(ok)solve(solve,move(start),group);
            for(auto& h:group){tested<<int(survivors.count(h));for(int n:h)tested<<' '<<n;tested<<endl;}at=end;cerr<<"root "<<id<<" tested "<<at<<" kept "<<survivors.size()<<endl;}
        int answer=survivors.size()>0;zeros+=!answer;open+=answer;cout<<"root "<<id<<" profiles "<<allH.size()<<" remain "<<survivors.size()<<endl;
        res<<id<<" "<<answer<<" "<<nodes<<"\n";res.flush();cout<<"root "<<id<<" status "<<answer<<" nodes "<<nodes<<endl;processed++;
        if(processed%20==0)cout<<processed<<" zero "<<zeros<<" local "<<open<<" quota "<<undone<<endl;
    }cout<<"total "<<processed<<" zero "<<zeros<<" local "<<open<<" quota "<<undone<<endl;
}
