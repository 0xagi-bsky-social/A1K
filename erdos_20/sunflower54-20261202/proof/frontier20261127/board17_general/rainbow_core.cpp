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
using namespace std;using V=vector<int>;constexpr int S=19,ALL=(1<<S)-1;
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
    while(getline(in,l)){istringstream s(l);int d; s>>d;if(d<7||d>10)continue;V f;int u;while(s>>u)f.push_back(u);bool ok=true;for(int a:f)for(int b:f)if(!(a&b))ok=false;if(ok)bank[d].push_back(f);}
    for(int r=1;r<=ALL;r++){if(popcount(unsigned(r))==3)trip.push_back(r);if(popcount(unsigned(r))==4)quad.push_back(r);}
    int mA=stoi(argv[1]),mB=stoi(argv[2]),mC=stoi(argv[3]),H=argc>4?stoi(argv[4]):19;const bool all=argc>5;
    array<long long,7> stats{};map<array<int,4>,int> patterns;int peak=0;ofstream out("rainbow_core_"+to_string(mA)+"_"+to_string(mB)+"_"+to_string(mC)+"_"+to_string(H)+".txt");
    for(auto A:bank[mA])for(auto sourceB:bank[mB]){
        sort(A.begin(),A.end());int first=span(A);auto Bset=placements(sourceB,first);
        // Quotient the actual A automorphisms, keeping exterior labels as given.
        V pp(first);iota(pp.begin(),pp.end(),0);vector<V> autos;do{if(image(A,pp)==A){V q=pp;for(int t=first;t<S;t++)q.push_back(t);autos.push_back(q);}}while(next_permutation(pp.begin(),pp.end()));
        for(auto B:Bset){
            bool repr=true;for(auto& p:autos)if(image(B,p)<B){repr=false;break;}if(!repr)continue;stats[0]++;
            int bspan=max(first,span(B));vector<unsigned char> good(1<<S),good4(1<<S);V qb;
            for(int z:trip)good[z]=safe(A,B,z);
            stats[1]++;
            const auto da=counts(A),db=counts(B);set<V> completed;
            for(auto C0:bank[mC]){
                int s=span(C0);auto dc=counts(C0);V order(s);iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[&](int j,int k){return dc[j]!=dc[k]?dc[j]>dc[k]:j<k;});
                array<V,8> end;for(int r:C0){int j=0;for(int i=0;i<s;i++)if(r>>order[i]&1)j=i;end[j].push_back(r);}
                V pat(s,-1);auto dfs=[&](auto&&self,int i,int used,int fresh)->void{
                    if(i<s){
                        int j=order[i];
                        for(int k=0;k<=min(fresh,S-1);k++)if(!(used>>k&1)){
                            pat[j]=k;bool ok=true;for(int r:end[i])if(!good[img(r,pat)]){ok=false;break;}
                            if(ok)self(self,i+1,used|(1<<k),max(fresh,k+1));
                        }
                        return;
                    }
                    V C=image(C0,pat);if(!completed.insert(C).second)return;stats[2]++;
                    int aa=0,bb=0,cc=0;for(int z:A)aa|=z;for(int z:B)bb|=z;for(int z:C)cc|=z;
                    array<int,4> sig{popcount(unsigned(aa&bb)),popcount(unsigned(aa&cc)),popcount(unsigned(bb&cc)),popcount(unsigned(aa|bb|cc))};
                    sort(sig.begin(),sig.begin()+3);patterns[sig]++;
                };dfs(dfs,0,0,bspan);
            }
        }
    }
    for(auto& [k,n]:patterns){cout<<"coded geometry";for(int j:k)cout<<' '<<j;cout<<" multiplicity "<<n<<endl;}cout<<"cell sizes "<<mA<<' '<<mB<<' '<<mC<<" disjoint "<<H<<" maximal candidate board "<<peak<<" counts:";for(auto n:stats)cout<<' '<<n;cout<<endl;
}
