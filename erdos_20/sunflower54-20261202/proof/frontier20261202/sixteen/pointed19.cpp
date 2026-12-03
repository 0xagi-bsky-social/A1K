// Exhaust all 4-transversals extending each complete high link, on 14 points.
// Uses individual row-intersection and residual capacity, with no marked-link prices.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
#ifndef SHORE_SATELLITES
#define SHORE_SATELLITES 13
#endif
constexpr int satelliteCount=SHORE_SATELLITES;
using S=unsigned;
bool bad(S a,S b,S c){return ((a&b)^(a&c))==0&&((a&b)^(b&c))==0;}
#ifdef SHORE_AUTOS
using Perm=array<int,satelliteCount>;
vector<Perm> symmetries(vector<S> const& unmarked){
    S used=0;for(S a:unmarked)used|=a;
    int span=bit_width(used);
    array<array<int,satelliteCount>,satelliteCount> counts{};
    for(S a:unmarked)for(S q=a;q;q&=q-1)for(S t=a;t;t&=t-1)++counts[countr_zero(q)][countr_zero(t)];
    vector<int> order(span);iota(order.begin(),order.end(),0);
    sort(order.begin(),order.end(),[&](int x,int y){return counts[x][x]>counts[y][y];});
    Perm image;for(int i=0;i<satelliteCount;i++)image[i]=i;
    vector<Perm> out;set<S> fixed(unmarked.begin(),unmarked.end());
    auto generate=[&](auto&& self,int n,S covered)->void{
        if(out.size()>=96)return;
        if(n==span){
            for(S a:unmarked){
                S b=0;for(S q=a;q;q&=q-1)b|=1u<<image[countr_zero(q)];
                if(!fixed.contains(b))return;
            }
            out.push_back(image);return;
        }
        int x=order[n];
        for(int y=0;y<span;y++)if(!(covered&(1u<<y))&&counts[x][x]==counts[y][y]){
            bool compatible=true;for(int j=0;j<n;j++)if(counts[x][order[j]]!=counts[y][image[order[j]]]){compatible=false;break;}
            if(!compatible)continue;
            image[x]=y;self(self,n+1,covered|(1u<<y));
        }
    };
    generate(generate,0,0);
    out.erase(remove_if(out.begin(),out.end(),[&](Perm const& a){for(int i=0;i<span;i++)if(a[i]!=i)return false;return true;}),out.end());
    return out;
}
#endif
#include "point_trace_guard.hpp"
int main(int argc,char**argv){
    assert(argc>=3&&argc<=8);int d=stoi(argv[2]);ifstream f(argv[1]);assert(f);
    int target=argc>=4?stoi(argv[3]):20, otherCap=argc>=5?stoi(argv[4]):7;
    int allowedAtCap=argc>=6?stoi(argv[5]):-1;
    bool allWitnesses=argc>=7&&string(argv[6])=="all";
    bool canonical=argc==8;set<int> eligible;
    if(canonical){ifstream ids(argv[7]);assert(ids);int id;while(ids>>id)eligible.insert(id);}
    auto weight=[](vector<S> const& star){
        int w=3*int(star.size())*int(star.size());
        for(unsigned i=0;i<star.size();i++)for(unsigned j=0;j<i;j++){
            S common=star[i]&star[j];w+=6*int(!common)-2*int(popcount(common)==2);
        }
        return w;
    };
    string text;int serial=0,roots=0,initialEmpty=0,witness=0;
    unsigned long long explored=0;
    while(getline(f,text)){
        istringstream s(text);int g;s>>g;if(g!=d)continue;
        int id=serial++;if(canonical&&!eligible.contains(id))continue;vector<S> fixed;S support=0;
        for(S v;s>>v;){fixed.push_back(v);support|=v;}
        if(support>=1u<<satelliteCount)continue;roots++;
        PointTraceGuard guard(d);const int needed=target-d;
        array<int,satelliteCount> left;left.fill(otherCap);
        int before=explored;
        for(S e:fixed)for(int v=0;v<satelliteCount;v++)left[v]-=bool(e&(1u<<v));
        bool contradiction=false;
        for(S e:fixed){
            int t=0;for(S z=e;z;z&=z-1)t+=left[countr_zero(z)];
            if(t<needed)contradiction=true;
        }
        if(contradiction||*min_element(left.begin(),left.end())<0){initialEmpty++;continue;}
        vector<S> available;
        for(S e=0;e<(1u<<satelliteCount);e++)if(popcount(e)==4){
            bool ok=true;
            for(S row:fixed){
                int c=popcount(row&e);if(!c){ok=false;break;}
                int cap=0;for(S q=row;q;q&=q-1)cap+=left[countr_zero(q)];
                if(c+needed-1>cap){ok=false;break;}
            }
            if(ok)available.push_back(e);
        }
        if(int(available.size())<needed){initialEmpty++;continue;}
#ifdef SHORE_P10
        S cycle=0;int best=int(available.size())+1;
        if(d==10&&target==20&&otherCap==10&&canonical)for(S z=support;z;z=(z-1)&support){
            if(popcount(z)!=5)continue;
            map<S,int> edges;bool cyclic=true;
            for(S k:fixed){S e=k&z;if(popcount(e)!=2){cyclic=false;break;}++edges[e];}
            if(!cyclic||edges.size()!=5)continue;
            array<int,satelliteCount> degree{};
            for(auto [e,n]:edges){if(n!=2){cyclic=false;break;}for(S w=e;w;w&=w-1)++degree[countr_zero(w)];}
            for(S w=z;w;w&=w-1)cyclic&=degree[countr_zero(w)]==2;
            if(!cyclic)continue;
            int escape=count_if(available.begin(),available.end(),[z](S r){return popcount(r&z)<=2;});
            if(escape<best){best=escape;cycle=z;}
        }
        if(cycle&&!best){++initialEmpty;continue;}
        if(cycle)stable_partition(available.begin(),available.end(),[cycle](S r){return popcount(r&cycle)<=2;});
#else
        S cycle=0;
#endif
#ifdef SHORE_AUTOS
        vector<Perm> autom=symmetries(fixed);
        if(cycle)autom.erase(remove_if(autom.begin(),autom.end(),[&](Perm const& a){
            S img=0;for(S z=cycle;z;z&=z-1)img|=1u<<a[countr_zero(z)];
            return img!=cycle;
        }),autom.end());
        vector<unsigned short> initialAutom(autom.size());
        iota(initialAutom.begin(),initialAutom.end(),0);
#endif
        // All nine-to-eleven fixed rows contain the high point.
        for(S& r:fixed)r|=1u<<satelliteCount;
        int maximumWeight=0;
        if(canonical){vector<S> star;for(S r:fixed)star.push_back(r&((1u<<satelliteCount)-1));maximumWeight=weight(star);}
        array<S,satelliteCount> initialTwins{};
        if(canonical)for(int x=0;x<satelliteCount;x++)for(int y=0;y<x;y++){
            bool same=all_of(fixed.begin(),fixed.end(),[x,y](S r){return ((r>>x)&1)==((r>>y)&1);});
            if(same&&((cycle>>x)&1)==((cycle>>y)&1))initialTwins[x]|=1u<<y;
        }
        vector<S> chosen=fixed;
        auto dfs=[&](auto&& self,vector<S> const& domain,int missing,array<S,satelliteCount> const& twins,const PointTraceGuard::Bits& candidates
#ifdef SHORE_AUTOS
            ,vector<unsigned short> const& stabilizer
#endif
        )->bool{
            ++explored;
            if(!missing){
                if(!guard.hall(candidates,chosen))return false;
                if(!allWitnesses)return true;
                cout<<"witness "<<id;for(S row:chosen)cout<<' '<<row;cout<<'\n';
                ++witness;return false;
            }
            if(int(domain.size())<missing)return false;
            array<int,satelliteCount> supply{};for(S r:domain)for(S q=r;q;q&=q-1)++supply[countr_zero(q)];
            for(int v=0;v<satelliteCount;v++)supply[v]=min({missing,supply[v],left[v]});
            int slots=allowedAtCap<0?satelliteCount:allowedAtCap-int(count(left.begin(),left.end(),0));
            if(slots<0)return false;
            auto capSum=[&](S r){
                int hits=0,atMax=0;for(;r;r&=r-1){
                    int v=countr_zero(r);hits+=supply[v];
                    atMax+=supply[v]>0&&supply[v]==left[v];
                }
                return hits-max(0,atMax-slots);
            };
            if(capSum((1u<<satelliteCount)-1)<4*missing)return false;
            vector<pair<S,int>> tight;for(S r:chosen){
                r &= (1u<<satelliteCount)-1;
                int cap=capSum(r);
                if(cap<missing)return false;
                if(cap<missing+3)tight.emplace_back(r,cap-missing+1);
            }
            vector<S> pool;
            for(S r:domain){
                bool ok=all_of(tight.begin(),tight.end(),[r](auto p){return popcount(r&p.first)<=p.second;});
                for(S q=r;ok&&q;q&=q-1)ok=supply[countr_zero(q)]>0;
                if(ok && (allowedAtCap<0 || capSum(r)>=4))pool.push_back(r);
            }
            if(int(pool.size())<missing)return false;
            for(int i=0;i+missing<=int(pool.size());i++){
                S r=pool[i];
                if(cycle&&missing==needed&&popcount(r&cycle)>2)break;
                if(canonical){
                    bool minimal=true;for(S q=r;q;q&=q-1)minimal&=!(twins[countr_zero(q)]&~r);
                    if(!minimal)continue;
                }
#ifdef SHORE_AUTOS
                bool leastImage=true;vector<unsigned short> stabilizerAfter;
                for(unsigned short u:stabilizer){
                    S transformed=0;for(S z=r;z;z&=z-1)transformed|=1u<<autom[u][countr_zero(z)];
                    if(transformed<r){leastImage=false;break;}
                    if(transformed==r)stabilizerAfter.push_back(u);
                }
                if(!leastImage)continue;
#endif
                int newMax=0;for(S q=r;q;q&=q-1)newMax+=left[countr_zero(q)]==1;
                if(newMax>slots)continue;
                auto options=candidates;if(!guard.add(options,chosen,r))continue;
                vector<S> next;
                for(int j=i+1;j<int(pool.size());j++){
                    S t=pool[j];if(!(r&t))continue;
                    if(none_of(chosen.begin(),chosen.end(),[r,t](S e){return bad(e,r,t);}))next.push_back(t);
                }
                if(int(next.size())+1<missing)continue;
                chosen.push_back(r);for(S v=r;v;v&=v-1)--left[countr_zero(v)];
                array<S,satelliteCount> childTwins{};
                bool maximal=true;
                if(canonical){
                    for(int x=0;x<satelliteCount;x++)childTwins[x]=twins[x]&(((r>>x)&1)?r:~r);
                    for(S q=r;q;q&=q-1){
                        int x=countr_zero(q);if(left[x])continue;
                        vector<S> star;for(S e:chosen)if(e&(1u<<x))star.push_back(e^(1u<<x));
                        // The grounded point p need not maximize weight among tied sites.
                    }
                }
                if(maximal&&self(self,next,missing-1,childTwins,options
#ifdef SHORE_AUTOS
                    ,stabilizerAfter
#endif
                ))return true;
                chosen.pop_back();for(S v=r;v;v&=v-1)++left[countr_zero(v)];
            }
            return false;
        };
        if(dfs(dfs,available,needed,initialTwins,guard.full
#ifdef SHORE_AUTOS
            ,initialAutom
#endif
        )){
            cout<<"witness "<<id;for(S v:chosen)cout<<' '<<v;cout<<endl;++witness;return 0;
        }
        if(roots%256==0)cout<<d<<" roots "<<roots<<" visited "<<explored<<" last "<<explored-before<<endl;
    }
    cout<<"degree "<<d<<" roots "<<roots<<" immediate "<<initialEmpty<<" nodes "<<explored<<" witnesses "<<witness<<endl;
}
