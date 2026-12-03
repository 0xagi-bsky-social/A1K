// Independent integer closure of the fixed order-56 maximum-fourteen sectors.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using I = int64_t;
constexpr I absent = -(I(1)<<55);
struct Token { int d,u,b; };
struct Link { int x,y; vector<int> ts; I val; };
struct Row { int e; array<uint16_t,4> ts; I val; };
using Grid = vector<vector<I>>;
Grid sites(const map<pair<int,int>,I>& prices,int hi,int lo,int B){
    Grid old(29,vector<I>(B+1,absent));old[0][0]=0;
    for(int j=0;j<hi+lo;j++){
        Grid next(29,vector<I>(B+1,absent));
        for(auto [k,v]:prices){
            auto [x,y]=k;
            if((x==0)!=(j<hi))continue;
            for(int a=x;a<=28;++a)for(int b=y;b<=B;++b)
                if(old[a-x][b-y]!=absent)next[a][b]=max(next[a][b],old[a-x][b-y]+v);
        }
        old.swap(next);
    }
    return old;
}
vector<I> members(const map<int,I>& prices,int n,int D,bool distinguish){
    vector<I> old(D+1,absent);old[0]=0;
    for(int j=0;j<n;j++){
        vector<I> next(D+1,absent);
        for(auto [e,v]:prices){
            if(distinguish&&j==0&&e<2)continue;
            for(int a=e;a<=D;a++)if(old[a-e]!=absent)next[a]=max(next[a],old[a-e]+v);
        }
        old.swap(next);
    }
    return old;
}
int main(int argc,char**argv){
    assert(argc==6||argc==7);
    ifstream tokenfile(argv[1]),linkfile(argv[2]),rowfile(argv[3],ios::binary),badfile(argv[4]),proof(argv[5]);
    assert(tokenfile&&linkfile&&rowfile&&badfile&&proof);
    vector<Token> tokens;
    int d,a,b,c;
    while(tokenfile>>d>>a>>b>>c){
        int t=a/4+b/4+c/4,u=d-1-t-a%4-b%4-c%4;
        tokens.push_back({d,u,3*(d+u)-t});
    }
    vector<array<int,4>> bad;string name;
    while(badfile>>d>>a>>b>>c>>name)bad.push_back({d,a,b,c});
    assert(!bad.empty());
    vector<Link> all_links;string line;
    while(getline(linkfile,line)){
        istringstream in(line);int w,span;in>>d>>span>>w;
        if(d<8||d>14||span>=18||(d==14&&w>852))continue;
        vector<int> ts;int t;
        while(in>>t)ts.push_back(t);
        assert(ts.size()==size_t(d));
        int x=14-d,y=852-94*x-w;assert(y>=0);
        all_links.push_back({x,y,ts,0});
    }
    vector<Row> all_rows;array<uint16_t,4> rr;
    while(rowfile.read(reinterpret_cast<char*>(rr.data()),sizeof(rr))){
        array<int,4> u,deg;int sum=0;
        for(int i=0;i<4;i++){
            auto t=tokens.at(rr[i]);u[i]=t.u;deg[i]=t.d;sum+=t.b;
        }
        sort(u.begin(),u.end(),greater<>());sort(deg.begin(),deg.end());
        if(deg[0]<8||deg[3]>14||deg[0]+deg[1]<19)continue;
        assert(sum%6==0);
        int g=57-sum/6;
        if(u[0]+u[1]+u[2]+2*g>60||u[1]>=8||u[0]+u[1]>16)continue;
        if(g==19&&((u[0]>=8&&u[1]>=7&&u[2]>=7)||(u[0]>=10&&u[1]>=6&&u[2]>=6)||(u[0]>=9&&u[1]>=7&&u[2]>=6)))continue;
        bool skip=false;
        for(auto [v,w,x,z]:bad)if(g==z&&u[0]>=v&&u[1]>=w&&u[2]>=x)skip=true;
        if(skip)continue;
        assert(g>=0&&g<=20);
        all_rows.push_back({20-g,rr,0});
    }
    struct Balance {vector<I> z;array<I,7> extras;};
    map<pair<int,int>,Balance> balance;
    if(argc==7){
        ifstream fp(argv[6]);int h,D,n;
        while(fp>>h>>D>>n){
            assert(n==int(tokens.size()));Balance v;v.z.resize(n);
            for(auto &p:v.z){assert(fp>>p);assert(abs(p)<=10000000);}
            for(auto &p:v.extras){assert(fp>>p);assert(abs(p)<=10000000);}
            assert(v.extras[6]<=0);balance[{h,D}]=v;
        }
        assert(fp.eof());
    }
    int h,D,nt;
    while(proof>>h>>D>>nt){
        assert(nt==int(tokens.size()));
        vector<I> z(nt);
        for(auto&v:z){assert(proof>>v);assert(abs(v)<=100000000000LL);}
        const int B=18*852-94*28-12432-6*D;
        auto links=all_links;auto rows=all_rows;
        erase_if(links,[&](const Link&l){return l.y>B;});
        for(auto&l:links)for(int t:l.ts)l.val-=z[t];
        for(auto&r:rows)for(int t:r.ts)r.val+=z[t];
        for(int round=0;;round++){
            auto n1=links.size(),n2=rows.size();
            map<pair<int,int>,I> lp;map<int,I> rp;
            for(auto&l:links){
                auto key=make_pair(l.x,l.y);
                auto[it,created]=lp.emplace(key,l.val);it->second=max(it->second,l.val);
            }
            for(auto&r:rows){
                auto[it,created]=rp.emplace(r.e,r.val);it->second=max(it->second,r.val);
            }
            auto A=sites(lp,h,18-h,B)[28][B], F=members(rp,56,D,true)[D];
            if(A==absent||F==absent||A+F<0){
                cout<<h<<" "<<D<<" closed iteration "<<round<<" best site "<<A<<" best row "<<F<<" sum "<<A+F<<endl;
                break;
            }
            auto omitHigh=sites(lp,h-1,18-h,B),omitLow=sites(lp,h,17-h,B);
            auto noMark=members(rp,55,D,false),mark=members(rp,55,D,true);
            erase_if(links,[&](const Link&l){
                I v=(l.x?omitLow:omitHigh)[28-l.x][B-l.y];
                return v==absent||v+l.val+F<0;
            });
            erase_if(rows,[&](const Row&r){
                if(r.e>D)return true;
                I v=(r.e>=2?noMark:mark)[D-r.e];
                return v==absent||v+r.val+A<0;
            });
            vector<bool> ok(nt);
            for(auto&l:links)for(int t:l.ts)ok[t]=true;
            erase_if(rows,[&](const Row&r){return any_of(r.ts.begin(),r.ts.end(),[&](int t){return !ok[t];});});
            fill(ok.begin(),ok.end(),false);
            for(auto&r:rows)for(int t:r.ts)ok[t]=true;
            erase_if(links,[&](const Link&l){return any_of(l.ts.begin(),l.ts.end(),[&](int t){return !ok[t];});});
            if(n1==links.size()&&n2==rows.size()){
                if(balance.contains({h,D})){
                    auto& v=balance.at({h,D});auto [one,top,shortage,loss,count,def,mark]=v.extras;
                    I p=0,q=0;
                    for(auto&l:links){
                        I a=one+top*(l.x==0)+shortage*l.x+loss*l.y;
                        for(int t:l.ts)a+=v.z[t];
                        p=min(p,a);
                    }
                    for(auto&r:rows){
                        I a=count+def*r.e+mark*(r.e>=2);
                        for(int t:r.ts)a-=v.z[t];
                        q=min(q,a);
                    }
                    I ub=18*one+h*top+28*shortage+B*loss+56*count+D*def+mark-18*p-56*q;
                    assert(ub<0);
                    cout<<h<<" "<<D<<" closed by whole family balance "<<ub<<" physical stars "<<n1<<" rows "<<n2<<endl;
                    break;
                }
                cout<<h<<" "<<D<<" open iteration "<<round<<" ceiling "<<A+F<<" physical stars "<<n1<<" rows "<<n2<<endl;
                break;
            }
        }
    }
    assert(proof.eof());
}
