// Independent reconstruction by placing complete edge sets on chosen six/seven-point supports.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;using V=vector<int>;using U=uint64_t;
constexpr int S=15,L=1<<S;
bool bad(int a,int b,int c){return !(((a&b)|(b&c)|(c&a))&~(a&b&c));}
V pts(int x){V v;while(x){v.push_back(countr_zero(unsigned(x)));x&=x-1;}return v;}
int embed(int z,const V& p){int y=0;while(z){y|=1<<p[countr_zero(unsigned(z))];z&=z-1;}return y;}
int sup(const V& f){int z=0;for(int x:f)z|=x;return z;}
vector<V> banks[11];map<pair<int,int>,vector<U>> compact;map<int,V> ltrip;V triples,quarters;
V lift(U w,const V& p){V out;const auto& tr=ltrip[p.size()];while(w){int i=countr_zero(w);w&=w-1;out.push_back(embed(tr[i],p));}return out;}
vector<V> supports(int s,int old){
    vector<V> out;for(int used=0;used<(1<<old);used++){
        V p=pts(used);if((int)p.size()>s||old+s-(int)p.size()>S)continue;
        for(int i=old;(int)p.size()<s;i++)p.push_back(i);out.push_back(p);
    }return out;
}
int D[3],h;long long pairs=0,cores=0,close[6]{};int unresolved=0,maxbranch=0;
bool permitted(const V& a,const V& b,int z){for(int x:a)for(int y:b)if(bad(x,y,z))return false;return true;}

map<V,V> signatures;set<V> closedOrbit;
V canonical(V one,V two){
    int sm=sup(one)|sup(two),k=popcount(unsigned(sm));V labels=pts(sm),to(S);
    for(int j=0;j<k;j++)to[labels[j]]=j;
    for(int& a:one)a=embed(a,to);for(int& a:two)a=embed(a,to);sort(one.begin(),one.end());sort(two.begin(),two.end());
    V raw=one;raw.push_back(-1);raw.insert(raw.end(),two.begin(),two.end());auto it=signatures.find(raw);if(it!=signatures.end())return it->second;
    map<pair<int,int>,V> groups;for(int j=0;j<k;j++){int a=0,b=0;for(int q:one)a+=q>>j&1;for(int q:two)b+=q>>j&1;groups[{a,b}].push_back(j);}
    vector<V> parts;for(auto &z:groups)parts.push_back(z.second);V best;
    auto label=[&](auto&&self,int i,int off)->void{
        if(i<(int)parts.size()){auto& g=parts[i];do{for(int j=0;j<(int)g.size();j++)to[g[j]]=off+j;self(self,i+1,off+g.size());}while(next_permutation(g.begin(),g.end()));return;}
        V a,b;for(int z:one)a.push_back(embed(z,to));for(int z:two)b.push_back(embed(z,to));sort(a.begin(),a.end());sort(b.begin(),b.end());a.push_back(-1);a.insert(a.end(),b.begin(),b.end());
        if(best.empty()||a<best)best=a;
    };label(label,0,0);signatures.emplace(raw,best);return best;
}
bool housing(V members,const V& A,const V& B,const V& C){
    vector<V> F{A,B,C};V fixed{15<<S};for(int i=0;i<3;i++)for(int t:F[i])fixed.push_back(t|(1<<(S+i)));
    array<int,S> frequency{};for(int t:fixed)for(int j:pts(t&(L-1)))if(++frequency[j]>14){close[0]++;return false;}
    V orbit;for(int i=0;i<3;i++){
        int j=(i+1)%3,k=(i+2)%3;if(sup(F[i])&(sup(F[j])|sup(F[k])))continue;
        if(popcount(unsigned(sup(F[j])|sup(F[k])))>8)continue;
        V a=canonical(F[i],{}),b=min(canonical(F[j],F[k]),canonical(F[k],F[j]));
        orbit=a;orbit.push_back(-2);orbit.insert(orbit.end(),b.begin(),b.end());break;
    }
    if(!orbit.empty()&&closedOrbit.count(orbit)){close[5]++;return false;}
    // Each stored entry below is inserted only after confirming that the representative is impossible.
    auto save=[&](){if(!orbit.empty())closedOrbit.insert(orbit);return false;};
    V cells;
    for(int t:members){
        bool ok=true;for(int j:pts(t))if(frequency[j]==14)ok=false;
        int disj=0;for(int q:fixed)disj+=!(q&t);if(disj>20)ok=false;
        if(ok&&permitted(A,C,t)&&permitted(B,C,t))cells.push_back(t);
    }
    if((int)cells.size()<h){close[1]++;return save();}
    for(int x:fixed){
        int misses=0,can=0;for(int t:fixed)misses+=!(x&t);for(int t:cells)can+=bool(x&t);
        if(h-can+misses>20){close[2]++;return save();}
    }
    int n=cells.size();vector<V> graph(n);for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        bool ok=true;for(int t:fixed)if(bad(cells[i],cells[j],t)){ok=false;break;}
        if(ok){graph[i].push_back(j);graph[j].push_back(i);}
    }
    V active;for(int j=0;j<n;j++)if(int(graph[j].size())>=h-1)active.push_back(j);
    if((int)active.size()<h){close[3]++;return save();}
    // Independent clique decision, sufficient even after dropping every further triple constraint.
    auto test=[&](auto&&self,V cand,int k)->bool{
        maxbranch=max(maxbranch,h-k);if(k==0)return true;
        if((int)cand.size()<k)return false;
        vector<V> c;for(int v:cand){int i=0;
            for(;i<(int)c.size();i++){bool edge=false;for(int q:c[i])if(find(graph[v].begin(),graph[v].end(),q)!=graph[v].end()){edge=true;break;}
                if(!edge)break;}if(i==(int)c.size())c.emplace_back();c[i].push_back(v);}
        if((int)c.size()<k)return false;
        while((int)cand.size()>=k){int v=cand.back();cand.pop_back();V next;
            for(int q:cand)if(find(graph[q].begin(),graph[q].end(),v)!=graph[q].end())next.push_back(q);
            if(self(self,next,k-1))return true;}
        return false;
    };
    if(!test(test,active,h)){close[4]++;return save();}
    return true;
}
int main(int argc,char**argv){
    for(int i=0;i<3;i++)D[i]=stoi(argv[1+i]);h=stoi(argv[4]);
    ifstream src("independent_intersecting_bank.txt");if(!src)return 2;string line;
    while(getline(src,line)){istringstream in(line);int d;in>>d;V f;int x;while(in>>x)f.push_back(x);banks[d].push_back(f);}
    for(int i=0;i<L;i++){if(popcount(unsigned(i))==3)triples.push_back(i);if(popcount(unsigned(i))==4)quarters.push_back(i);}
    for(int s:{6,7}){for(int z:triples)if(z<(1<<s))ltrip[s].push_back(z);}
    for(int d:{D[1],D[2]})for(auto f:banks[d]){
        int s=popcount(unsigned(sup(f)));if(s!=6&&s!=7)throw runtime_error("unexpected template");
        V p(s);iota(p.begin(),p.end(),0);set<U> bank;
        do{U k=0;for(int x:f){int z=embed(x,p),j=lower_bound(ltrip[s].begin(),ltrip[s].end(),z)-ltrip[s].begin();k|=U(1)<<j;}bank.insert(k);}while(next_permutation(p.begin(),p.end()));
        auto& v=compact[{d,s}];v.insert(v.end(),bank.begin(),bank.end());
    }
    for(auto& [k,v]:compact){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
    map<pair<int,int>,vector<V>> boards;
    for(auto A:banks[D[0]]){
        int a=popcount(unsigned(sup(A)));if(a!=6)throw runtime_error("A support");
        for(int bs:{6,7})for(auto p:supports(bs,a))for(U bb:compact[{D[1],bs}]){
            V B=lift(bb,p);int present=bit_width(unsigned(sup(A)|sup(B)));pairs++;
            vector<unsigned char> good(L);for(int x:triples)good[x]=permitted(A,B,x);
            V shell;for(int x:quarters)if(permitted(A,B,x))shell.push_back(x);if(int(shell.size())<h)continue;
            for(int s:{6,7}){if(compact[{D[2],s}].empty())continue;
                auto& deck=boards[{s,present}];if(deck.empty())deck=supports(s,present);
                for(auto& label:deck){const auto& reduced=ltrip[s];U live=0;
                    for(int i=0;i<(int)reduced.size();i++)if(good[embed(reduced[i],label)])live|=U(1)<<i;
                    if(popcount(live)<D[2])continue;
                    for(U z:compact[{D[2],s}])if(!(z&~live)){
                        cores++;V C=lift(z,label);
                        if(housing(shell,A,B,C)){++unresolved;if(unresolved==1)cerr<<"first open among "<<cores<<endl;}
                    }
                }
            }
        }
    }
    cout<<"types "<<D[0]<<' '<<D[1]<<' '<<D[2]<<" H "<<h<<" second color "<<pairs<<" third color "<<cores<<" exclusions";
    for(auto x:close)cout<<' '<<x;cout<<" maximum clique-search depth "<<maxbranch<<" unexcluded "<<unresolved<<endl;
    return unresolved?1:0;
}
