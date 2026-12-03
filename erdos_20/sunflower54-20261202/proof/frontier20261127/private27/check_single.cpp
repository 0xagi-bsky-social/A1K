// Solver-free columnwise replay of the single-private minimum-support systems.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <climits>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using L=int64_t;
using Port=array<L,4>;
using Counts=array<int,8>;
constexpr int pos[3][3]={{1,3,5},{2,3,6},{4,5,6}};
struct Column {Counts h{};int d=0,loss,w,marked,lo,hi,cross;array<Port,3> roles{};};
int choose(int x,int m){if(m>x)return 0;if(!m)return 1;if(m==1)return x;if(m==2)return x*(x-1)/2;return x*(x-1)*(x-2)/6;}
struct Triple {array<pair<int,int>,3> groups{};int n=0,wanted=1;L y=0;};
int witness(const Triple& t,const Counts& size,const Counts& h){
    array<int,3> a{1,0,0};
    for(int z=0;z<t.n;z++){
        auto [g,m]=t.groups[z];array<int,3>b{};
        for(int i=0;i<=min(2,m);i++){
            int q=choose(h[g],i)*choose(size[g]-h[g],m-i);
            for(int j=i;j<=2;j++)b[j]+=a[j-i]*q;
        }a=b;
    }
    return a[2];
}
int main(int argc,char**argv){
    if(argc!=3)return 2;filesystem::path p=argv[1];ifstream jobs(p/"single_jobs.txt"),cert(p/argv[2]);assert(jobs&&cert);
    vector<Column> cols;
    for(int tagged:{0,1}){
        ifstream in(p/(tagged?"one_mate.txt":"one_ordinary.txt"));assert(in);array<int,16> row{};
        while(in>>row[0]){
            for(int j=1;j<16;j++)in>>row[j];Column c;
            for(int j=0;j<7;j++){c.d+=row[j];c.h[j]=row[j];}c.h[7]=tagged;c.d+=tagged;
            c.loss=row[7];c.w=row[8];c.marked=row[9];c.lo=row[13];c.hi=row[14];c.cross=row[15];
            for(int j=0;j<3;j++)c.roles[j]={row[pos[j][0]],row[pos[j][1]],row[pos[j][2]],row[10+j]+(L(tagged)<<35)};
            cols.push_back(c);
        }
    }
    // Invert the three possible marked ports to avoid rescanning most columns.
    array<map<Port,vector<int>>,3> postings;
    for(int i=0;i<int(cols.size());i++)for(int j=0;j<3;j++)postings[j][cols[i].roles[j]].push_back(i);
    int idx,kind,ncert,done=0,strict=0,empty=0;L margin,minimum=LLONG_MAX;
    while(cert>>idx>>kind>>margin>>ncert){
        assert(idx==done++);vector<L> y(ncert);for(L& z:y)cert>>z;
        int allowed,sumW=0,deg=0;assert(jobs>>allowed);
        Counts size{};size.fill(-1);size[7]=2;
        array<map<Port,int>,3> copies;array<map<Port,L>,3> price;
        vector<L>b;
        for(int j=0;j<3;j++){
            int d,w,m;assert(jobs>>d>>w>>m);deg=max(deg,d);sumW+=w;
            auto& v=copies[j];array<int,3> counts{};
            for(int q=0;q<m;q++){Port z;for(auto& t:z)jobs>>t;v[z]++;for(int k=0;k<3;k++)counts[k]+=z[k];}
            v[Port{}]+=23-m;
            for(auto& [z,c]:v){
                price[j][z]=ncert&&c?y.at(b.size()):0;
                if(c)b.push_back(c);
            }
            for(int k=0;k<3;k++){
                int c=pos[j][k],u=4-popcount(unsigned(c));assert(counts[k]%u==0);
                int val=counts[k]/u;assert(size[c]<0||size[c]==val);size[c]=val;
            }
        }
        size[0]=55;for(int k=1;k<=7;k++)size[0]-=size[k];assert(0<=size[0]&&size[0]<=20);
        int g=size[0];b.push_back(4*g);int eq=b.size();
        for(int v:{allowed/1000000,sumW+3-11940,sumW+3-216*(55-g),1,3*g*(g-1),-3*g*(g-1),-6*g*max(0,55-g-20),-g*(g-1)})b.push_back(v);
        vector<Triple> terms;
        for(int i=0;i<8;i++)for(int j=i;j<8;j++)for(int k=j;k<8;k++){
            if(((i&j&~k)|(i&k&~j)|(j&k&~i))!=0)continue;
            Triple t;
            for(int z:{i,j,k}){
                if(!t.n||t.groups[t.n-1].first!=z)t.groups[t.n++]={z,1};else t.groups[t.n-1].second++;
            }
            for(int a=0;a<t.n;a++){auto [z,m]=t.groups[a];t.wanted*=choose(size[z],m);}
            if(!t.wanted)continue;
            if(ncert&&(t.y=y.at(b.size())))terms.push_back(t);
            b.push_back(-t.wanted);
        }
        if(kind==2){assert(b.size()==y.size());for(int j=0;j<ncert;j++)assert(abs(y[j])<=1000000&&(j<eq||y[j]>=0));}
        int rare=0;array<int,3> length{};
        for(int j=0;j<3;j++)for(const auto& [z,c]:copies[j])length[j]+=postings[j][z].size();
        rare=min_element(length.begin(),length.end())-length.begin();
        L best=LLONG_MAX;int allowedCols=0;
        for(auto& [z,count]:copies[rare])for(int index:postings[rare][z]){
            auto& c=cols[index];if(c.loss>allowed||(deg>=16&&c.d>15)||(g>=19&&c.h[0]>11))continue;
            bool ok=true;for(int j=0;j<7;j++)ok&=c.h[j]<=size[j];
            L cost=0;
            for(int j=0;j<3;j++){auto it=price[j].find(c.roles[j]);if(it==price[j].end()){ok=false;break;}cost+=it->second;}
            if(!ok)continue;
            allowedCols++;if(kind!=2)continue;
            int k=eq-1;
            for(int v:{c.h[0],c.loss/1000000,-c.w,-c.marked,int(c.d>=16),c.lo,-c.hi,-c.cross,-(c.h[0]*(c.h[0]-1)/2+c.h[0]*c.h[0]/4)})cost+=y[k++]*v;
            for(auto& t:terms)cost-=t.y*witness(t,size,c.h);
            best=min(best,cost);
        }
        if(kind==2){
            assert(allowedCols);L rhs=0;for(int i=0;i<ncert;i++)rhs+=b[i]*y[i];
            L gap=23*best-rhs;assert(gap>0&&gap==margin);strict++;minimum=min(minimum,gap);
        }else if(kind==1){assert(!allowedCols);empty++;}
        if(done%5000==0)cout<<done<<" checked "<<strict<<" strict"<<endl;
    }
    cout<<"complete "<<done<<" systems, "<<strict<<" strict, "<<empty<<" empty; minimum integer margin "<<minimum<<endl;
}
