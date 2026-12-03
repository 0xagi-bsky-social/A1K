// Cross-check the fixed seventeen-root inventory argument in integer arithmetic.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using Counts=array<int,5>;
using Roles=array<int,4>;
using Row=array<uint16_t,4>;
using I=int64_t;
struct Star {int role,degree,weight; vector<int> tokens;};
struct Type {int cell,degree,weight;};
struct Signature {array<int,4> tokens; Counts demand; int group,weight;};
static constexpr int inf=1000000, floorW=12492;
const Roles physical={0,8,11,36};
const Roles required={5,7,4,1};
array<Counts,4> best;
// Integer maximum assignment by insertion of successive degree slots.
// The state records only the number of occupied slots in each of the four roles.
int maxWeight(Counts const& hist,Roles const& caps){
    const int size=6*8*5*2;const Roles stride={1,6,48,240};
    array<int,size> dp,next;dp.fill(-inf);dp[0]=0;
    vector<pair<int,Roles>> states;
    for(int a=0;a<=caps[0];++a)for(int b=0;b<=caps[1];++b)
    for(int c=0;c<=caps[2];++c)for(int d=0;d<=caps[3];++d)
        states.push_back({a+b*6+c*48+d*240,{a,b,c,d}});
    for(int j=0;j<5;++j)for(int rep=0;rep<hist[j];++rep){
        next.fill(-inf);
        for(auto const& [i,at]:states)if(dp[i]>-inf)
            for(int g=0;g<4;++g)if(at[g]<caps[g])
                next[i+stride[g]]=max(next[i+stride[g]],dp[i]+best[g][j]);
        dp=next;
    }
    return dp[states.back().first];
}
vector<I> readVector(filesystem::path const& path){
    ifstream f(path);if(!f)return {};
    string raw{istreambuf_iterator<char>(f),{}};auto p=raw.find("\"p\"");
    assert(p!=string::npos);p=raw.find('[',p);auto q=raw.find(']',p);
    string nums=raw.substr(p+1,q-p-1);replace(nums.begin(),nums.end(),',',' ');
    vector<I> out;I v;istringstream in(nums);while(in>>v){assert(abs(v)<=120000000);out.push_back(v);}return out;
}
int main(int argc,char** argv){
    if(argc!=6)return 2;
    ifstream tokenfile(argv[1]),stars(argv[2]),raw(argv[3],ios::binary),forbid(argv[4]);assert(tokenfile&&stars&&raw&&forbid);
    vector<Type> types;int d,a,b,c;
    while(tokenfile>>d>>a>>b>>c){
        int rep=a/4+b/4+c/4,u=d-1-rep-a%4-b%4-c%4;
        types.push_back({u,d,3*(d+u)-rep});
    }
    int n=types.size(); vector<array<int,4>> bad;int g;string s;
    while(forbid>>a>>b>>c>>g>>s)bad.push_back({a,b,c,g});assert(!bad.empty());
    for(auto& v:best)v.fill(-inf);
    vector<Star> all;
    while(getline(stars,s)){
        int w;istringstream in(s);in>>g>>d>>w;auto it=find(physical.begin(),physical.end(),g);
        if(it==physical.end()||d<10||d>14)continue;
        int j=int(it-physical.begin()),t;Star star{j,d,w,{}};
        while(in>>t)star.tokens.push_back(t);
        assert(int(star.tokens.size())==d);int sum=0;
        for(int t:star.tokens)sum+=types.at(t%n).weight;assert(sum==w);
        all.push_back(move(star));best[j][d-10]=max(best[j][d-10],w);
    }
    // Order of groups follows first occurrence on the canonical root. Last means p-free.
    const vector<int> rootTokens={1028,1032,1025,1038,1033,1039,-1};
    const vector<int> rowCounts={1,2,2,3,3,6,39};
    ifstream center(filesystem::path(argv[2]).parent_path()/"complete_56_18.roots");assert(center);
    string line;for(int j=0;j<=9;++j)assert(getline(center,line));
    istringstream fixed(line);int id,rootWeight,span;fixed>>id>>rootWeight>>span;
    assert(id==9&&rootWeight==1257&&span==12);
    map<int,int> roleTotals,tokenTotals;for(int x,j=0;j<span;++j){assert(fixed>>x);++roleTotals[x];}
    roleTotals[0]=17-span;int sumW=0;for(int t,j=0;j<17;++j){assert(fixed>>t);++tokenTotals[t];sumW+=types.at(t).weight;}
    assert(sumW==rootWeight);
    for(int j=0;j<4;++j)assert(roleTotals[physical[j]]==required[j]);
    tokenTotals[-1]=39;for(int j=0;j<7;++j)assert(tokenTotals[rootTokens[j]]==rowCounts[j]);
    Row r;vector<Signature> rows;
    while(raw.read(reinterpret_cast<char*>(r.data()),sizeof r)){
        Counts hist{};array<int,4> u{};int peak=-1,wt=0;bool ok=true;
        for(int i=0;i<4;++i){
            auto [cell,k,score]=types.at(r[i]);u[i]=cell;wt+=score;
            if(k==17){if(peak>=0)ok=false;peak=r[i];}
            else if(k<10||k>14||cell>8)ok=false;
            else ++hist[k-10];
        }
        if(!ok)continue;
        auto it=find(rootTokens.begin(),rootTokens.end(),peak);if(it==rootTokens.end())continue;
        sort(u.begin(),u.end());assert(wt%6==0);
        int graphDegree=57-wt/6;
        if(u[2]>=8||u[3]+u[2]>16||u[3]+u[2]+u[1]+2*graphDegree>60)continue;
        if(graphDegree==19&&((u[3]>=8&&u[2]>=7&&u[1]>=7)||(u[3]>=10&&u[2]>=6&&u[1]>=6)||(u[3]>=9&&u[2]>=7&&u[1]>=6)))continue;
        for(auto [hi,mid,low,v]:bad)if(graphDegree==v&&u[3]>=hi&&u[2]>=mid&&u[1]>=low)ok=false;
        if(!ok)continue;
        Signature row{{},hist,int(it-rootTokens.begin()),wt};
        for(int i=0;i<4;++i)row.tokens[i]=types.at(r[i]).degree==17?2*n:r[i]+(peak>=0?n:0);
        rows.push_back(row);
    }
    int scalar=0,empty=0,strict=0,open=0,total=0;
    for(int a=0;a<=17;++a)for(int b=0;b<=17-a;++b)for(int c=0;c<=17-a-b;++c)for(int d=0;d<=17-a-b-c;++d){
        int e=17-a-b-c-d;Counts hist{a,b,c,d,e};if(10*a+11*b+12*c+13*d+14*e!=207)continue;
        ++total;int bound=1257+maxWeight(hist,required);
        for(auto v:hist)cout<<v<<' ';
        if(bound<floorW){++scalar;cout<<"moment "<<bound<<'\n';continue;}
        array<Counts,4> threshold;
        for(int i=0;i<4;++i)for(int j=0;j<5;++j){
            threshold[i][j]=inf;if(!hist[j])continue;auto rem=hist;auto caps=required;--rem[j];--caps[i];
            threshold[i][j]=floorW-1257-maxWeight(rem,caps);
        }
        vector<Star const*> used;vector<Signature const*> rs;
        for(auto& x:all)if(x.weight>=threshold[x.role][x.degree-10])used.push_back(&x);
        for(auto& x:rows){bool ok=true;for(int j=0;j<5;++j)if(x.demand[j]>hist[j])ok=false;if(ok)rs.push_back(&x);}
        vector<bool> seen(2*n+1);
        for(;;){
            fill(seen.begin(),seen.end(),false);for(auto r:rs)for(int t:r->tokens)seen[t]=true;
            erase_if(used,[&](auto s){for(int t:s->tokens)if(!seen[t])return true;return false;});
            fill(seen.begin(),seen.end(),false);seen.back()=true;for(auto s:used)for(int t:s->tokens)seen[t]=true;
            if(!erase_if(rs,[&](auto r){for(int t:r->tokens)if(!seen[t])return true;return false;}))break;
        }
        Roles hc{};Counts dc{};vector<int> rt(7);
        for(auto s:used){++hc[s->role];++dc[s->degree-10];}for(auto r:rs)++rt[r->group];
        bool dead=find(hc.begin(),hc.end(),0)!=hc.end()||find(rt.begin(),rt.end(),0)!=rt.end();
        for(int j=0;j<5;++j)if(hist[j]&&!dc[j])dead=true;
        if(dead){++empty;cout<<"empty\n";continue;}
        string file="last17";for(int v:hist)file+="_"+to_string(v);
        vector<I> p=readVector(filesystem::path(argv[5])/(file+".json"));
        if(p.empty()){++open;cout<<"open\n";continue;}
        vector<int> index(2*n,-1);int k=0;for(int j=0;j<2*n;++j)if(seen[j])index[j]=k++;
        int degree=k+4,group=degree+5,tail=group+7;
        assert(int(p.size())==tail+3);for(int j=tail;j<tail+3;++j)assert(p[j]<=0);
        I value=I(floorW-1257)*p[tail]+I(floorW)*p[tail+1]+p[tail+2];
        vector<I> lo(4+7,numeric_limits<I>::max());
        for(auto s:used){
            I cost=p[k+s->role]+p[degree+s->degree-10]+p[tail]*s->weight;
            for(int j:s->tokens){assert(index.at(j)>=0);cost+=p[index[j]];}
            lo[s->role]=min(lo[s->role],cost);
        }
        for(auto r:rs){
            I cost=p[group+r->group]+p[tail+1]*r->weight+p[tail+2]*(57-r->weight/6<=18);
            for(int j:r->tokens)if(j!=2*n){assert(index.at(j)>=0);cost-=p[index[j]];}
            lo[4+r->group]=min(lo[4+r->group],cost);
        }
        for(int i=0;i<4;++i)value+=required[i]*(p[k+i]-lo[i]);
        for(int j=0;j<5;++j)value+=hist[j]*p[degree+j];
        for(int j=0;j<7;++j)value+=rowCounts[j]*(p[group+j]-lo[4+j]);
        assert(value<0);++strict;cout<<"integer "<<value<<" links "<<used.size()<<" rows "<<rs.size()<<'\n';
    }
    assert(total==198);cout<<"total "<<total<<" role moment "<<scalar<<" empty "<<empty<<" strict "<<strict<<" outstanding "<<open<<endl;
    return open?3:0;
}
