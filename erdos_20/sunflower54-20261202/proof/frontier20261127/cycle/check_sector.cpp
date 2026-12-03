// Independent physical-domain and integer replay of order-55/56 sector prices.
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
using I=int64_t;constexpr I neg=-(I(1)<<55);
struct Token{int d,u,b;};struct Star{int x,w;vector<int> t;};struct Row{int e;array<uint16_t,4> t;};
struct Price{I rate;vector<I> z;};struct Bal{vector<I> z,extra;};
vector<I> dp(map<int,I>const& vals,int total,int A,int B,int mode){
    vector<I> best(total+1,neg);best[0]=0;
    for(int i=0;i<A+B;i++){
        vector<I> next(total+1,neg);
        for(auto[k,v]:vals){
            if(mode==1&&((i<A)!=(k==0)))continue;
            if(mode==2&&i<A&&k<2)continue;
            for(int j=k;j<=total;j++)if(best[j-k]!=neg)next[j]=max(next[j],best[j-k]+v);
        }
        best.swap(next);
    }return best;
}
template<class T>void raise(map<int,I>& m,int k,T v){auto it=m.find(k);if(it==m.end())m.emplace(k,v);else it->second=max<I>(it->second,v);}
int main(int argc,char**argv){
    assert(argc==9||argc==10);
    int N=stoi(argv[1]),M=stoi(argv[2]),S=stoi(argv[3]);
    ifstream tf(argv[4]),lf(argv[5]),rf(argv[6],ios::binary),bf(argv[7]),pf(argv[8]);assert(tf&&lf&&rf&&bf&&pf);
    vector<Token> ts;int d,a,b,c;while(tf>>d>>a>>b>>c){
        int triple=a/4+b/4+c/4,u=d-1-triple-a%4-b%4-c%4;ts.push_back({d,u,3*(d+u)-triple});
    }
    string name;vector<array<int,4>> forbidden;
    while(bf>>a>>b>>c>>d>>name)forbidden.push_back({a,b,c,d});
    assert(!forbidden.empty());
    int minimum=N-49;
    if(M==14&&N==56)minimum=8;
    if(M==17)minimum=N==56?9:N-48;
    auto degreeOK=[&](int d){return d>=minimum&&d<=M&&!(d>=16&&d<M)&&!(M==17&&d==15);};
    vector<Star> allS;string line;set<vector<int>> seen;
    while(getline(lf,line)){
        istringstream in(line);int k,span,w;in>>k>>span>>w;
        if(span>=S||!degreeOK(k))continue;
        vector<int> word;int t;while(in>>t)word.push_back(t);
        assert(int(word.size())==k);
        sort(word.begin(),word.end());if(!seen.insert(word).second)continue;
        allS.push_back({M-k,w,move(word)});
    }
    vector<Row> allR;array<uint16_t,4> rr;
    while(rf.read(reinterpret_cast<char*>(rr.data()),sizeof(rr))){
        array<int,4> u,ds;int sc=0,hi=0;bool ok=true;
        for(int i=0;i<4;i++){
            auto t=ts.at(rr[i]);u[i]=t.u;ds[i]=t.d;sc+=t.b;hi+=t.d>=16;ok&=degreeOK(t.d);
            if(M==17&&t.d!=17&&t.u>=9)ok=false;
            if(M==17&&N==56&&t.d==17&&(t.u<8||t.u>9))ok=false;
        }
        if(!ok||hi>1)continue;assert(sc%6==0);
        int g=N+1-sc/6,sum=u[0]+u[1]+u[2]+u[3];
        for(int i=0;i<4;i++)if(ds[i]==N-49&&sum-u[i]+2*g>59)ok=false;
        sort(u.begin(),u.end(),greater<>());sort(ds.begin(),ds.end());
        if(!ok||u[0]+u[1]+u[2]+2*g>60||u[1]>=8||u[0]+u[1]>16||ds[0]+ds[1]<N-(N==56||M<=15?37:38))continue;
        if(g==19&&((u[0]>=10&&u[1]>=6&&u[2]>=6)||(u[0]>=9&&u[1]>=7&&u[2]>=6)||(u[0]>=8&&u[1]>=7&&u[2]>=7)))continue;
        for(auto[a,b,c,v]:forbidden)if(g==v&&u[0]>=a&&u[1]>=b&&u[2]>=c)ok=false;
        if(ok){assert(g>=0&&g<=20);allR.push_back({20-g,rr});}
    }
    int ns,nc,nt;pf>>nt>>ns>>nc;assert(nt==int(ts.size())&&ns>0);
    vector<Price> seeds(ns);for(auto&v:seeds){pf>>v.rate;v.z.resize(nt);for(I&t:v.z){assert(pf>>t);assert(abs(t)<100000000000LL);}}
    vector<vector<I>> sp(ns),rp(ns);
    for(int k=0;k<ns;k++){
        for(auto&s:allS){I v=s.w*seeds[k].rate;for(int t:s.t)v-=seeds[k].z[t];sp[k].push_back(v);}
        for(auto&r:allR){I v=0;for(int t:r.t)v+=seeds[k].z[t];rp[k].push_back(v);}
    }
    vector<vector<int>> roots(1);
    if(argc==10){
        roots.clear();ifstream input(argv[9]);string text;assert(input);
        while(getline(input,text)){
            istringstream in(text);int id,span;in>>id>>span;vector<int> anchor;
            for(int j=0;j<M;j++){int face,token,t;in>>face>>token;anchor.push_back(token);for(int k=0;k<6;k++)in>>t;}
            assert(id==int(roots.size())&&span<S);sort(anchor.begin(),anchor.end());roots.push_back(anchor);
        }
        assert(!roots.empty());
    }
    for(int caseid=0;caseid<nc;caseid++){
        int h,D,has;assert(pf>>h>>D>>has);Bal bal;
        if(has){bal.z.resize(nt);bal.extra.resize(7);for(I&z:bal.z)assert(pf>>z);for(I&z:bal.extra)assert(pf>>z);assert(bal.extra[6]<=0);}
        const int X=S*M-4*N,W=6*N*(N-19)+6*D;
        for(int root=0;root<int(roots.size());root++){
        if(argc==10)cout<<"root "<<root<<" ";
        vector<int> ss,rs;for(int i=0;i<int(allS.size());i++)if(allS[i].x<=X&&
            (argc==9||allS[i].x>0||allS[i].t==roots[root]))ss.push_back(i);
        for(int i=0;i<int(allR.size());i++)if(allR[i].e<=D)rs.push_back(i);
        // Independent full-domain token elimination, without trusting the Python database.
        auto supported=[&](){
            vector<bool> present(nt);for(int j:rs)for(int t:allR[j].t)present[t]=true;
            erase_if(ss,[&](int j){for(int t:allS[j].t)if(!present[t])return true;return false;});
            fill(present.begin(),present.end(),false);for(int j:ss)for(int t:allS[j].t)present[t]=true;
            erase_if(rs,[&](int j){for(int t:allR[j].t)if(!present[t])return true;return false;});
        };
        supported();bool closed=false;
        for(int it=0;!closed;it++){
            auto s0=ss.size(),r0=rs.size();
            for(int k=0;k<ns;k++){
                map<int,I> sv,rv;
                for(int j:ss)raise(sv,allS[j].x,sp[k][j]);
                for(int j:rs)raise(rv,allR[j].e,rp[k][j]);
                I P=dp(sv,X,h,S-h,1)[X],F=dp(rv,D,1,N-1,2)[D],target=I(W)*seeds[k].rate;
                if(P==neg||F==neg||P+F<target){
                    cout<<h<<" "<<D<<" impossible by integer optimum on sweep "<<it<<" margin "<<(P==neg||F==neg?neg:P+F-target)<<endl;
                    closed=true;break;
                }
                auto top=dp(sv,X,h-1,S-h,1),other=dp(sv,X,h,S-h-1,1);
                auto free=dp(rv,D,0,N-1,2),mark=dp(rv,D,1,N-2,2);
                erase_if(ss,[&](int j){int x=allS[j].x;I rem=(x?other:top)[X-x];return rem==neg||rem+sp[k][j]+F<target;});
                erase_if(rs,[&](int j){int e=allR[j].e;I rem=(e>=2?free:mark)[D-e];return rem==neg||rem+rp[k][j]+P<target;});
                supported();
            }
            if(closed)break;
            if(ss.size()!=s0||rs.size()!=r0)continue;
            if(has){
                auto&v=bal.extra;I p=0,q=0;
                for(int j:ss){auto&s=allS[j];I a=v[0]+v[1]*(s.x==0)+v[2]*s.x+v[3]*s.w;for(int t:s.t)a+=bal.z[t];p=min(p,a);}
                for(int j:rs){auto&r=allR[j];I a=v[4]+v[5]*r.e+v[6]*(r.e>=2);for(int t:r.t)a-=bal.z[t];q=min(q,a);}
                I bound=S*v[0]+h*v[1]+X*v[2]+W*v[3]+N*v[4]+D*v[5]+v[6]-S*p-N*q;
                cout<<h<<" "<<D<<(bound<0?" strict ":" open balance ")<<bound<<" links "<<ss.size()<<" rows "<<rs.size()<<endl;
            }else cout<<h<<" "<<D<<" unresolved links "<<ss.size()<<" rows "<<rs.size()<<endl;
            break;
        }
        }
    }
}
