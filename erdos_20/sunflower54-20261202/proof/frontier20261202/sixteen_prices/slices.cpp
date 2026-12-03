// Exact integer tests for fixed degree populations and simultaneous loads on the sixteen central rows.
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
#include <string>
#include <vector>
using namespace std;
using Grade=array<int,10>;
#include "../sixteen/assignment_bounds.hpp"
using Scores=array<int,18>;
using Domains=array<int,18>;
constexpr int unavailable=-100000;
struct Scope { vector<int> sites; vector<array<int,3>> accepted; };
struct Rate {int a;array<int,16>b;bool operator<(const Rate&o)const{return pair(a,b)<pair(o.a,o.b);} };
struct Test {int rhs;int mx[19][10];};
vector<Scope> scopes;vector<Test> tests;
vector<int> classes(18,1);
bool propagate(Domains &dom,const Grade&P){
    while(true){
        auto before=dom;
        for(const auto&s:scopes){
            array<int,3> live{};
            for(const auto&t:s.accepted){bool ok=true;for(int j=0;j<int(s.sites.size());j++)ok&=bool(dom[s.sites[j]]&(1<<t[j]));
                if(ok)for(int j=0;j<int(s.sites.size());j++)live[j]|=1<<t[j];}
            for(int j=0;j<int(s.sites.size());j++){dom[s.sites[j]]&=live[j];if(!dom[s.sites[j]])return false;}
        }
        for(const auto& t:tests){
            int m[19][10]{};
            for(int i=0;i<18;i++)for(int g=0;g<10;g++)m[i][g]=dom[i]&(1<<g)?t.mx[i][g]:unavailable;
            AssignmentBounds bd(classes,P,m);
            if(bd.optimum<t.rhs)return false;
            for(int i=0;i<17;i++)for(int q=dom[i];q;q&=q-1){
                int g=countr_zero(unsigned(q));
                if(bd.rest[i][g]+m[i][g]<t.rhs)dom[i]&=~(1<<g);
                if(!dom[i])return false;
            }
        }
        if(dom==before)return true;
    }
}
int main(int argc,char**argv){
    assert(argc==5);string path=argv[1];int root=stoi(argv[2]);ifstream in(path+"/domain_"+to_string(root)+".txt"),rel(path+"/compat_"+to_string(root)+".txt"),hist(argv[3]);ofstream output(argv[4]);assert(in&&rel&&hist&&output);
    int id,span,wRoot;in>>id>>span>>wRoot;assert(id==root);Scores rootRow{};rootRow[0]=16;rootRow[1]=wRoot;for(int j=2;j<18;j++)in>>rootRow[j];
    assert(accumulate(rootRow.begin()+2,rootRow.end(),0)==wRoot);
    vector<vector<Scores>> bank(18);bank[17].push_back(rootRow);
    for(int i=0;i<17;i++){string word;int j,n;in>>word>>j>>n;assert(word=="site"&&i==j&&n);
        for(int u=0;u<n;u++){Scores r;for(int &val:r)assert(bool(in>>val));bank[i].push_back(r);}
    }
    for(string word;rel>>word;){Scope sc;int k=word=="row"?3:2;assert(word=="row"||word=="pair");sc.sites.resize(k);for(int& u:sc.sites)rel>>u;int n;rel>>n;
        for(int i=0;i<n;i++){array<int,3>v{};for(int j=0;j<k;j++){rel>>v[j];v[j]-=7;}sc.accepted.push_back(v);}
        scopes.push_back(move(sc));}
    assert(scopes.size()>=16);
    array<unsigned,17> site{};for(int i=0;i<16;i++)for(int u:scopes[i].sites)site[u]|=1u<<i;
    set<Rate> unique; vector<Rate> order;
    auto add=[&](int a,unsigned mask,int charge){Rate rt{};rt.a=a;for(int j=0;j<16;j++)rt.b[j]=charge*int((mask>>j)&1);if(unique.insert(rt).second)order.push_back(rt);};
    add(1,0,0);add(0,65535,1);add(1,65535,-1);add(1,65535,2);
    for(auto m:site)if(m){add(0,m,1);add(1,m,-1);}
    for(int i=0;i<16;i++)add(0,1u<<i,1);
    for(const auto& rt:order){
        Test t;int base=rt.a;for(int v:rt.b)base=min(base,rt.a+v);assert(base>=0);
        t.rhs=222*(55*rt.a+accumulate(rt.b.begin(),rt.b.end(),0))+18*base;
        for(auto& g:t.mx)fill(g,g+10,unavailable);
        for(int i=0;i<18;i++)for(auto r:bank[i]){
            int z=rt.a*r[1];for(int j=0;j<16;j++)z+=rt.b[j]*r[2+j];
            t.mx[i][r[0]-7]=max(t.mx[i][r[0]-7],z);
        }tests.push_back(t);
    }
    int count=0,kept=0;array<int,18> possible{};for(int i=0;i<18;i++)for(auto r:bank[i])possible[i]|=1<<(r[0]-7);
    for(string line;getline(hist,line);){istringstream h(line);Grade P;for(int&g:P)h>>g;assert(P[9]==1);if(P[0])continue;count++;
        int mask=0;for(int j=0;j<10;j++)if(P[j])mask|=1<<j;
        Domains D=possible;for(auto &v:D)v&=mask;
        if(propagate(D,P)){
            kept++;for(int v:P)output<<v<<' ';for(int v:D)output<<v<<' ';output<<'\n';
        }
        if(count%250==0)cout<<"root "<<id<<" examined "<<count<<" retained "<<kept<<endl;
    }
    cout<<"terminal "<<id<<" profiles "<<count<<" retained "<<kept<<" integral price directions "<<tests.size()<<endl;
}
