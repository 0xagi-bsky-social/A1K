// Three singleton cells of a four-set induce three intersecting triple systems.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <vector>
using namespace std;using V=vector<int>;constexpr int S=14,ALL=(1<<S)-1;
bool sf(int a,int b,int c){return ((a&b)^(a&c))==0&&((a&b)^(b&c))==0;}
int img(int m,const V& p){int z=0;for(;m;m&=m-1)z|=1<<p[countr_zero(unsigned(m))];return z;}
V image(const V& f,const V&p){V out;for(int r:f)out.push_back(img(r,p));sort(out.begin(),out.end());return out;}
int span(const V& f){int a=0;for(int r:f)a|=r;return bit_width(unsigned(a));}
array<int,S> counts(const V& f){array<int,S>a{};for(int r:f)for(int t=r;t;t&=t-1)++a[countr_zero(unsigned(t))];return a;}
vector<V> bank[11];V trip,quad;
set<V> placements(const V& f,int left){
    const int s=span(f);set<V> result;
    for(int in=0;in<(1<<left);in++){
        if(popcount(unsigned(in))>s)continue;
        V p;for(int j=0;j<left;j++)if(in>>j&1)p.push_back(j);
        while((int)p.size()<s)p.push_back(left+int(p.size())-popcount(unsigned(in)));
        do{result.insert(image(f,p));}while(next_permutation(p.begin(),p.end()));
    }
    return result;
}
bool safe(const V& a,const V& b,int c){for(int x:a)for(int y:b)if(sf(x,y,c))return false;return true;}
string str(const V& f){string s;for(int x:f)s+=to_string(x)+",";return s;}
int main(int argc,char**argv){
    ifstream in("../../frontier20261120_push/next/all_links.txt");string l;
    while(getline(in,l)){istringstream s(l);int d; s>>d;if(d<4||d>10)continue;V f;int u;while(s>>u)f.push_back(u);bool ok=true;for(int a:f)for(int b:f)if(!(a&b))ok=false;if(ok)bank[d].push_back(f);}
    for(int r=1;r<=ALL;r++){if(popcount(unsigned(r))==3)trip.push_back(r);if(popcount(unsigned(r))==4)quad.push_back(r);}
    int mA=stoi(argv[1]),mB=stoi(argv[2]),mC=stoi(argv[3]),H=argc>4?stoi(argv[4]):19;const bool all=argc>5;
    array<long long,7> stats{};int peak=0;array<long long,5> ext{};ofstream out("singleton_four_"+to_string(mA)+"_"+to_string(mB)+"_"+to_string(mC)+"_"+to_string(H)+".txt");
    for(auto A:bank[mA])for(auto sourceB:bank[mB]){
        sort(A.begin(),A.end());int first=span(A);auto Bset=placements(sourceB,first);
        // Quotient the actual A automorphisms, keeping exterior labels as given.
        V pp(first);iota(pp.begin(),pp.end(),0);vector<V> autos;do{if(image(A,pp)==A){V q=pp;for(int t=first;t<S;t++)q.push_back(t);autos.push_back(q);}}while(next_permutation(pp.begin(),pp.end()));
        for(auto B:Bset){
            bool repr=true;for(auto& p:autos)if(image(B,p)<B){repr=false;break;}if(!repr)continue;stats[0]++;
            int bspan=max(first,span(B));vector<unsigned char> good(1<<S),good4(1<<S);V qb;
            for(int z:trip)good[z]=safe(A,B,z);
            for(int z:quad)if(safe(A,B,z))qb.push_back(z);
            if(int(qb.size())<H)continue;stats[1]++;
            const auto da=counts(A),db=counts(B);set<V> completed;
            for(auto C0:bank[mC]){
                int s=span(C0);auto dc=counts(C0);V order(s);iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[&](int j,int k){return dc[j]!=dc[k]?dc[j]>dc[k]:j<k;});
                vector<V> end(s);for(int r:C0){int j=0;for(int i=0;i<s;i++)if(r>>order[i]&1)j=i;end[j].push_back(r);}
                V pat(s,-1);auto dfs=[&](auto&&self,int i,int used,int fresh)->void{
                    if(i<s){
                        int j=order[i];
                        for(int k=0;k<=min(fresh,S-1);k++)if(!(used>>k&1)&&da[k]+db[k]+dc[j]<=14){
                            pat[j]=k;bool ok=true;for(int r:end[i])if(!good[img(r,pat)]){ok=false;break;}
                            if(ok)self(self,i+1,used|(1<<k),max(fresh,k+1));
                        }
                        return;
                    }
                    V C=image(C0,pat);if(!completed.insert(C).second)return;stats[2]++;
                    auto cc=counts(C);int capacity=0;for(int j=0;j<S;j++)capacity+=min(H>=19?11:14,14-da[j]-db[j]-cc[j]);
                    if(capacity<4*H)return;stats[3]++;
                    V cells;for(int z:qb)if(safe(A,C,z)&&safe(B,C,z))cells.push_back(z);
                    peak=max(peak,int(cells.size()));if(int(cells.size())<H)return;stats[4]++;
                    int cap=0;auto incid=counts(cells);for(int k=0;k<S;k++)cap+=min({H>=19?11:14,14-da[k]-db[k]-cc[k],incid[k]});if(cap<4*H)return;stats[5]++;
                    // Each member of H meets the other H-1 members.
                    while(!cells.empty()){V next;for(int z:cells){int hit=0;for(int v:cells)hit+=bool(v&z);if(hit>=H)next.push_back(z);}if(next.size()==cells.size())break;cells.swap(next);}
                    if((int)cells.size()<H)return;stats[6]++;
                    for(int z=0;z<S;z++)cc[z]+=da[z]+db[z];
                    vector<V> colors{A,B,C};V allT,dem;for(int d=0;d<3;d++)for(int t:colors[d]){
                        int missed=0;for(int e=0;e<3;e++)if(d!=e)for(int v:colors[e])missed+=!(v&t);
                        allT.push_back(t);dem.push_back(H-20+missed);}
                    V scored;for(int q:cells){int missing=1;for(int t:allT)missing+=!(q&t);bool fits=missing<=20;
                        for(int w=q;w;w&=w-1)fits&=cc[countr_zero(unsigned(w))]<14;
                        if(fits)scored.push_back(q);}
                    if((int)scored.size()<H){ext[0]++;return;}
                    for(int i=0;i<int(allT.size());i++){int ct=0;for(int q:scored)ct+=bool(q&allT[i]);if(ct<dem[i]){ext[1]++;return;}}
                    const int len=scored.size();vector<V> adj(len);for(int i=0;i<len;i++)for(int j=i+1;j<len;j++){
                        int a=scored[i],b=scored[j];if(!(a&b))continue;bool ok=true;for(int v:allT)if(sf(v,a,b)){ok=false;break;}
                        if(ok){adj[i].push_back(j);adj[j].push_back(i);}}
                    V live;for(int i=0;i<len;i++)if((int)adj[i].size()>=H-1)live.push_back(i);
                    if((int)live.size()<H){ext[2]++;return;}
                    sort(live.begin(),live.end(),[&](int i,int j){return adj[i].size()!=adj[j].size()?adj[i].size()>adj[j].size():i<j;});
                    V ind(len,-1);int bound=0;for(int q:live){vector<bool> used(bound);for(int e:adj[q])if(ind[e]>=0)used[ind[e]]=true;
                        int z=0;while(z<bound&&used[z])++z;ind[q]=z;bound=max(bound,z+1);}
                    if(bound<H){ext[3]++;return;}
                    ext[4]++;
                    if(all||ext[4]<=20){out<<str(A)<<' '<<str(B)<<' '<<str(C)<<' '<<str(scored)<<'\n';}

                };dfs(dfs,0,0,bspan);
            }
        }
    }
    cout<<"cell sizes "<<mA<<' '<<mB<<' '<<mC<<" disjoint "<<H<<" maximal candidate board "<<peak<<" counts:";for(auto n:stats)cout<<' '<<n;cout<<" extension stages:";for(auto v:ext)cout<<' '<<v;cout<<endl;
}
