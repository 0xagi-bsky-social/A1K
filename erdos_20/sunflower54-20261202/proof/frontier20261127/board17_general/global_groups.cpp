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
using namespace std;using V=vector<int>;constexpr int S=24,ALL=(1<<S)-1;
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
int h,maxbranch=0;long long close[6]{};map<V,V> signatures;set<V> closedOrbit,openOrbit;
int sup(const V& f){int z=0;for(int x:f)z|=x;return z;}
int embed(int x,const V& f){return img(x,f);}
V pts(int x){V f;for(;x;x&=x-1)f.push_back(countr_zero(unsigned(x)));return f;}
bool bad(int x,int y,int z){return !(((x&y)|(y&z)|(x&z))&~(x&y&z));}
bool permitted(const V& a,const V& b,int z){return safe(a,b,z);}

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

    // Complete disjointness across two nonempty shores forces each H to hit a whole shore.
    // Both shores are intersecting, since the opposite shore supplies a common disjoint row.
    const int m=fixed.size()-1; V nbr(m);set<int> intersections;
    for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(!(fixed[i+1]&fixed[j+1]))nbr[i]|=1<<j;
    auto obstruct=[&](int y){
        if(!y)return false;
        int x=0;for(int q:nbr)x+=(q&y)==y;
        return x+popcount(unsigned(y))+h>40;
    };
    for(int q:nbr)if(obstruct(q)){close[0]++;return false;}
    for(int q:nbr)if(q){
        V more{q};for(int old:intersections){int v=old&q;if(v&& !intersections.count(v)){
            if(obstruct(v)){close[0]++;return false;}more.push_back(v);}}
        for(int v:more)intersections.insert(v);
    }
    const int everything=(1<<m)-1;set<int> groups;
    int off=0;
    for(const V& cl:F){groups.insert(((1<<cl.size())-1)<<off);off+=cl.size();}
    for(int j=0;j<m;j++)groups.insert(1<<j);
    auto cliques=[&](auto&&self,int base,int possible,int used)->void{
        if(groups.size()>8192)return; // Dropping later group constraints only relaxes the test.
        if(!(possible|used)){groups.insert(base);return;}
        int any=(possible|used)&-(possible|used),u=countr_zero(unsigned(any));
        int extend=possible&(nbr[u]|any);
        for(;extend;extend&=extend-1){int v=extend&-extend,j=countr_zero(unsigned(v));
            int hits=everything&~nbr[j]&~v;
            self(self,base|v,possible&hits,used&hits);possible&=~v;used|=v;}
    };
    cliques(cliques,0,everything,0);
    for(int group:groups)if(popcount(unsigned(group))>=20){close[0]++;return false;}
    V orbit;for(int i=0;i<3;i++){
        int j=(i+1)%3,k=(i+2)%3;if(sup(F[i])&(sup(F[j])|sup(F[k])))continue;
        if(popcount(unsigned(sup(F[j])|sup(F[k])))>8)continue;
        V a=canonical(F[i],{}),b=min(canonical(F[j],F[k]),canonical(F[k],F[j]));
        orbit=a;orbit.push_back(-2);orbit.insert(orbit.end(),b.begin(),b.end());break;
    }
    if(!orbit.empty()&&closedOrbit.count(orbit)){close[5]++;return false;} if(!orbit.empty()&&openOrbit.count(orbit))return true;
    // Each stored entry below is inserted only after confirming that the representative is impossible.
    auto save=[&](){if(!orbit.empty())closedOrbit.insert(orbit);return false;};
    V cells;int occupied=sup(A)|sup(B)|sup(C);int outside=1<<28;
    for(int t=occupied;;t=(t-1)&occupied){
        int card=popcount(unsigned(t));
        if(card<=4&&permitted(A,B,t)&&permitted(A,C,t)&&permitted(B,C,t)){
            int miss=0;for(int q:fixed)miss+=!(q&t);
            if(miss<=20){
                const int caps[]={1,2,6,20,20};int copies=caps[4-card];
                for(int i=0;i<copies;i++)cells.push_back(t|(card<4?outside:0));
            }
        }
        if(!t)break;
    }
    if((int)cells.size()<h){close[1]++;return save();}
    for(int x:fixed){
        int misses=0,can=0;for(int t:fixed)misses+=!(x&t);for(int t:cells)can+=bool(x&t);
        if(h-can+misses>20){close[2]++;return save();}
    }
    int n=cells.size();vector<V> graph(n);for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        bool ok=true;
        int x=cells[i],y=cells[j];
        // Distinct rows above the same 3-trace have different private fourth labels.
        if(x==y&&popcount(unsigned(x&~outside))==3){x&=~outside;y&=~outside;}
        for(int t:fixed)if(bad(x,y,t)){ok=false;break;}
        if(ok){graph[i].push_back(j);graph[j].push_back(i);}
    }
    V active;for(int j=0;j<n;j++)if(int(graph[j].size())>=h-1)active.push_back(j);
    if((int)active.size()<h){close[3]++;return save();}
    // Independent clique decision, sufficient even after dropping every further triple constraint.
    V picked,resource;vector<V> uses(n);map<int,int> label;
    for(int i=0;i<n;i++){
        int t=cells[i]&~outside;for(int q=t;q;q=(q-1)&t){
            int k=popcount(unsigned(q));if(k>3)continue;
            auto [it,newkey]=label.emplace(q,label.size());
            if(newkey){int base=0;for(int r:fixed)base+=(q&r)==q;
                int limit=(k==1?20:k==2?6:2)-base;
                if(k==1&&h>=19)limit=min(limit,11);resource.push_back(limit);}
            uses[i].push_back(it->second);
        }
    }
    V hitMask(n);for(int i=0;i<n;i++)for(int j=0;j<m;j++)if(cells[i]&fixed[j+1])hitMask[i]|=1<<j;
    for(int group:groups){
        int cap=20-popcount(unsigned(group));if(cap>=h)continue;
        int id=resource.size();resource.push_back(cap);
        for(int i=0;i<n;i++)if((hitMask[i]&group)==group)uses[i].push_back(id);
    }
    active.erase(remove_if(active.begin(),active.end(),[&](int e){for(int j:uses[e])if(resource[j]<=0)return true;return false;}),active.end());

    V demand(fixed.size()),counted(fixed.size()),kind(fixed.size(),0),groupsize(3);
    for(int j=1;j<(int)fixed.size();j++)kind[j]=(j<=int(A.size())?0:j<=int(A.size()+B.size())?1:2);
    for(int j=0;j<(int)fixed.size();j++){int miss=0;for(int t:fixed)miss+=!(t&fixed[j]);demand[j]=max(0,h+miss-20);}
    vector<array<int,4>> power(cells.size());
    for(int j=0;j<(int)cells.size();j++)for(int t=1;t<(int)fixed.size();t++)if(cells[j]&fixed[t]){power[j][kind[t]]++;power[j][3]++;}
    auto test=[&](auto&&self,V cand,int k)->bool{
        int missing[4]{};for(int j=1;j<(int)fixed.size();j++){int d=demand[j]-counted[j];if(d<=0)continue;int covered=0;
            for(int q:cand)if(cells[q]&fixed[j]){if(++covered>=d)break;}
            if(d>min(k,covered))return false;missing[kind[j]]+=d;missing[3]+=d;}
        for(int group=0;group<4;group++)if(missing[group]>0){int freq[32]{};for(int q:cand)freq[power[q][group]]++;
            int left=k,sum=0;for(int a=30;a>0&&left;a--){int b=min(left,freq[a]);sum+=a*b;left-=b;}if(sum<missing[group])return false;}

        maxbranch=max(maxbranch,h-k);if(k==0){for(int t:fixed){int miss=0;for(int q:fixed)miss+=!(q&t);for(int q:picked)miss+=!(cells[q]&t);if(miss>20)return false;}return true;}
        if((int)cand.size()<k)return false;
        vector<V> c;for(int v:cand){int i=0;
            for(;i<(int)c.size();i++){bool edge=false;for(int q:c[i])if(find(graph[v].begin(),graph[v].end(),q)!=graph[v].end()){edge=true;break;}
                if(!edge)break;}if(i==(int)c.size())c.emplace_back();c[i].push_back(v);}
        if((int)c.size()<k)return false;
        while((int)cand.size()>=k){int v=cand.back();cand.pop_back();V next;
            for(int q:cand)if(find(graph[q].begin(),graph[q].end(),v)!=graph[q].end())next.push_back(q);
            int z=cells[v]&~outside;bool ok=true;for(int j:uses[v])if(resource[j]<=0)ok=false;
            for(int i=0;ok&&i<int(picked.size());i++)for(int j=0;j<i;j++){
                int a=cells[picked[i]],b=cells[picked[j]],c=cells[v],nf=!!(a&outside)+!!(b&outside)+!!(c&outside);
                if(nf<=1&&bad(a&~outside,b&~outside,c&~outside)){ok=false;break;}
            }
            if(ok){for(int j:uses[v])resource[j]--;picked.push_back(v);for(int j=1;j<(int)fixed.size();j++)counted[j]+=bool(cells[v]&fixed[j]);
                 next.erase(remove_if(next.begin(),next.end(),[&](int e){for(int t:uses[e])if(!resource[t])return true;return false;}),next.end());
                 bool result=self(self,next,k-1);for(int j=1;j<(int)fixed.size();j++)counted[j]-=bool(cells[v]&fixed[j]);picked.pop_back();for(int j:uses[v])resource[j]++;if(result)return true;}}
        return false;
    };
    if(!test(test,active,h)){close[4]++;return save();}
    if(!orbit.empty())openOrbit.insert(orbit);return true;
}
int main(int argc,char**argv){
    ifstream in("../../frontier20261120_push/next/all_links.txt");string l;
    while(getline(in,l)){istringstream s(l);int d; s>>d;if(d<1||d>10)continue;V f;int u;while(s>>u)f.push_back(u);bool ok=true;for(int a:f)for(int b:f)if(!(a&b))ok=false;if(ok)bank[d].push_back(f);}
    for(int a=0;a<S;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++)trip.push_back((1<<a)|(1<<b)|(1<<c));
    int mA=stoi(argv[1]),mB=stoi(argv[2]),mC=stoi(argv[3]),H=argc>4?stoi(argv[4]):19;const bool all=argc>5;h=H;long long open=0;
    array<long long,7> stats{};map<array<int,4>,int> patterns;int peak=0;ofstream out("global_groups_"+to_string(mA)+"_"+to_string(mB)+"_"+to_string(mC)+"_"+to_string(H)+".txt");
    for(auto A:bank[mA])for(auto sourceB:bank[mB]){
        sort(A.begin(),A.end());int first=span(A);auto Bset=placements(sourceB,first);
        // Quotient the actual A automorphisms, keeping exterior labels as given.
        V pp(first);iota(pp.begin(),pp.end(),0);vector<V> autos;do{if(image(A,pp)==A){V q=pp;for(int t=first;t<S;t++)q.push_back(t);autos.push_back(q);}}while(next_permutation(pp.begin(),pp.end()));
        for(auto B:Bset){
            bool repr=true;for(auto& p:autos)if(image(B,p)<B){repr=false;break;}if(!repr)continue;stats[0]++;
            int bspan=max(first,span(B));static vector<unsigned char> good(1<<S);V qb;
            int oncore=(1<<bspan)-1;good[0]=safe(A,B,0);
            for(int j=0;j<bspan;j++){int q=1<<j;good[q]=safe(A,B,q);
                for(int k=0;k<j;k++){int t=q|(1<<k);good[t]=safe(A,B,t);
                    for(int l=0;l<k;l++){int w=t|(1<<l);good[w]=safe(A,B,w);}}}
            stats[1]++;
            const auto da=counts(A),db=counts(B);set<V> completed;
            for(auto C0:bank[mC]){
                int s=span(C0);auto dc=counts(C0);V order(s);iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[&](int j,int k){return dc[j]!=dc[k]?dc[j]>dc[k]:j<k;});
                vector<V> end(s);for(int r:C0){int j=0;for(int i=0;i<s;i++)if(r>>order[i]&1)j=i;end[j].push_back(r);}
                V pat(s,-1);auto dfs=[&](auto&&self,int i,int used,int fresh)->void{
                    if(i<s){
                        int j=order[i];
                        for(int k=0;k<=min(fresh,S-1);k++)if(!(used>>k&1)){
                            pat[j]=k;bool ok=true;for(int r:end[i])if(!good[img(r,pat)&oncore]){ok=false;break;}
                            if(ok)self(self,i+1,used|(1<<k),max(fresh,k+1));
                        }
                        return;
                    }
                    V C=image(C0,pat);if(!completed.insert(C).second)return;stats[2]++;
                    int aa=0,bb=0,cc=0;for(int z:A)aa|=z;for(int z:B)bb|=z;for(int z:C)cc|=z;
                    array<int,4> sig{popcount(unsigned(aa&bb)),popcount(unsigned(aa&cc)),popcount(unsigned(bb&cc)),popcount(unsigned(aa|bb|cc))};
                    sort(sig.begin(),sig.begin()+3);patterns[sig]++;
                    if(housing({},A,B,C)){open++;if(open<=10){out<<str(A)<<' '<<str(B)<<' '<<str(C)<<endl;}}
                };dfs(dfs,0,0,bspan);
            }
        }
    }
    for(auto& [k,n]:patterns){cout<<"coded geometry";for(int j:k)cout<<' '<<j;cout<<" multiplicity "<<n<<endl;}cout<<"relaxed neighborhoods "<<open<<" maximum decision depth "<<maxbranch<<" stage counts:";for(auto v:close)cout<<' '<<v;cout<<endl;cout<<"cell sizes "<<mA<<' '<<mB<<' '<<mC<<" disjoint "<<H<<" maximal candidate board "<<peak<<" counts:";for(auto n:stats)cout<<' '<<n;cout<<endl;
}
