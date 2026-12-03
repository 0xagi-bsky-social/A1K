// Orbit census of unordered pairs of outside rows compatible with the sixteen fixed rows.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
struct Group{vector<int>p;explicit Group(int n):p(n,-1){}int get(int x){return p[x]<0?x:p[x]=get(p[x]);}
    void mix(int x,int y){x=get(x);y=get(y);if(x==y)return;if(p[x]>p[y])swap(x,y);p[x]+=p[y];p[y]=x;}};
int id(int x,int y){if(x<y)swap(x,y);return x*(x-1)/2+y;}
int main(int argc,char**argv){
    assert(argc==3);ifstream in(argv[1]);ofstream o(argv[2],ios::binary);assert(in&&o);
    vector<int>K(16);for(int&r:K)in>>r;int count;in>>count;vector<array<int,17>>gs(count);
    for(auto&g:gs)for(int&v:g)in>>v;
    for(auto g:gs){set<int>r,from(K.begin(),K.end());for(int e:K){int t=0;for(int i=0;i<17;i++)if(e>>i&1)t|=1<<g[i];r.insert(t);}assert(r==from);}
    vector<int>S;array<int,1<<17> idx{};for(int b=0;b<(1<<17);b++)if(popcount(unsigned(b))==4){idx[b]=S.size();S.push_back(b);}
    int n=S.size(),n2=n*(n-1)/2;Group ps(n),pairs(n2);vector<unsigned char> good(n2);
    for(int a=0;a<n;a++)for(int b=0;b<a;b++){
        int t=S[a]&S[b];good[id(a,b)]=none_of(K.begin(),K.end(),[&](int e){return (e&(S[a]|S[b]))==t;});}
    Group pts(17),eds(16);
    for(auto g:gs){vector<int> perm(n);
        for(int j=0;j<n;j++){
            int t=0;for(int m=S[j];m;m&=m-1)t|=1<<g[countr_zero(unsigned(m))];
            perm[j]=idx[t];ps.mix(j,perm[j]);}
        for(int j=0;j<17;++j)pts.mix(j,g[j]);
        for(int e=0;e<16;e++){int t=0;for(int x=K[e];x;x&=x-1)t|=1<<g[countr_zero(unsigned(x))];eds.mix(e,find(K.begin(),K.end(),t)-K.begin());}
        for(int a=0;a<n;a++)for(int b=0;b<a;b++)if(good[id(a,b)]){
            int t=id(perm[a],perm[b]);assert(good[t]);pairs.mix(id(a,b),t);}
    }
    auto classes=[](Group&part){
        vector<int> compact(part.p.size(),-1);int used=0;for(int j=0;j<int(compact.size());j++){int k=part.get(j);if(compact[k]<0)compact[k]=used++;}return compact;};
    auto G=classes(ps);vector<int> vid(n);for(int j=0;j<n;j++)vid[j]=G[ps.get(j)];
    vector<int> pc(n2,-1);int C=0;for(int j=0;j<n2;j++)if(good[j]){int k=pairs.get(j);if(pc[k]<0)pc[k]=C++;}
    vector<int> pv,pe;for(int j=0;j<17;j++)if(pts.get(j)==j)pv.push_back(j);
    for(int j=0;j<16;j++)if(eds.get(j)==j)pe.push_back(j);
    int width=4+pv.size()+36*pe.size();
    vector<int> data(C*width);
    vector<vector<int>> trace(pe.size(),vector<int>(n));
    for(int j=0;j<int(pe.size());j++)for(int a=0;a<n;a++){int k=0;for(int x=K[pe[j]];x;x&=x-1){if(S[a]&(x&-x))trace[j][a]|=1<<k;k++;}}
    for(int a=0;a<n;a++)for(int b=0;b<a;b++)if(good[id(a,b)]){
        int g=pc[pairs.get(id(a,b))];auto*row=&data[g*width];int t=S[a]&S[b];int s=min(vid[a],vid[b]),d=max(vid[a],vid[b]);
        if(!row[0]){row[1]=s;row[2]=d;row[3]=popcount(unsigned(t));}
        assert(s==row[1]&&d==row[2]&&popcount(unsigned(t))==row[3]);row[0]++;
        for(int j=0;j<int(pv.size());j++)row[4+j]+=(t>>pv[j])&1;
        for(int j=0;j<int(pe.size());j++){int x=trace[j][a],y=trace[j][b];if(x<y)swap(x,y);
            row[4+pv.size()+36*j+x*(x+1)/2+y]++;}
    }
    auto put=[&](const vector<int>&v){o.write(reinterpret_cast<const char*>(v.data()),v.size()*4);};
    put({n,C,int(pv.size()),int(pe.size()),width});put(pv);put(pe);put(vid);put(data);
    cout<<"outside orbits "<<*max_element(vid.begin(),vid.end())+1<<" legal pair orbits "<<C<<" point reps "<<pv.size()<<" edge reps "<<pe.size()<<" width "<<width<<endl;
}
