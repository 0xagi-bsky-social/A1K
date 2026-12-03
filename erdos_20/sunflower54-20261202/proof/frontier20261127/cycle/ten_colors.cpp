// Enumerate the colors of each cyclic class induced by two adjacent low-degree vertices.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using V=array<int,18>;
using Bits=uint64_t;
struct Color { V x{}; int loss=0; };
struct Search {
    int n,k,h,D,room,base; V e{},b{},x{},inside{}; vector<vector<int>> adj;
    array<array<vector<Color>,50>,20> colors;
    long long one=0,pairs=0,maximal=0,cyclic=0,other=0;
    void generate(int j,int total){
        if(total>19)return;
        int avail=0;for(int i=j;i<h;i++)avail+=b[i];
        if(total+avail<19-D)return;
        if(j==h){
            int loss=0;
            for(int i=0;i<h;i++)if(x[i]){
                int l=e[i]+inside[i]-1;
                if(l<0)return;
                loss+=l*x[i];
            }
            int other=0, shift=19;
            for(int i=0;i<h;i++){other+=(b[i]-x[i])*max(0,e[i]-1);shift+=x[i]*(inside[i]-1);}
            if(loss+other<=room){assert(0<=shift&&shift<50);colors[total][shift].push_back({x,loss});one++;}
            return;
        }
        for(int a=0;a<=min(b[j],19-total);a++){
            if(a&&inside[j]+e[j]>1+room)continue;
            bool ok=true;
            for(int i:adj[j])if(i<j&&x[i]&&inside[i]+a+e[i]>1+room){ok=false;break;}
            if(!ok)continue;
            x[j]=a;for(int i:adj[j])inside[i]+=a;
            generate(j+1,total+a);
            for(int i:adj[j])inside[i]-=a;
        }
        x[j]=0;
    }
    bool is_cyclic(const vector<Bits>& rows) {
        vector<Bits> quotient=rows;
        sort(quotient.begin(),quotient.end());quotient.erase(unique(quotient.begin(),quotient.end()),quotient.end());
        int l=quotient.size();if(l%3!=2)return false;
        int z=(l+1)/3;vector<int> rep;
        for(Bits q:quotient)rep.push_back(find(rows.begin(),rows.end(),q)-rows.begin());
        vector<Bits> Q(l);
        for(int i=0;i<l;i++)for(int j=0;j<l;j++)if(quotient[i]>>rep[j]&1)Q[i]|=Bits(1)<<j;
        if(z==1)return l==2 && Q[0]==2 && Q[1]==1;
        vector<vector<int>> cycle(l);
        for(int i=0;i<l;i++){
            if(popcount(Q[i])!=z)return false;
            for(int j=0;j<l;j++)if(i!=j&&popcount(Q[i]&Q[j])==z-1)cycle[i].push_back(j);
            if(cycle[i].size()!=2)return false;
        }
        vector<int> pos{0,cycle[0][0]};
        while(int(pos.size())<l){
            int j=pos.back(),last=pos[pos.size()-2];
            int u=cycle[j][0]==last?cycle[j][1]:cycle[j][0];
            if(find(pos.begin(),pos.end(),u)!=pos.end())return false;
            pos.push_back(u);
        }
        for(int i=0;i<l;i++)for(int j=0;j<l;j++)
            if(bool(Q[pos[i]]>>pos[(i+j)%l]&1)!=(z<=j&&j<2*z))return false;
        return true;
    }
    void check(const V& a,const V& c){
        vector<int> cls{-1,-1},color{1,2};
        for(int i=0;i<h;i++)for(int j=0;j<b[i];j++){
            cls.push_back(i);color.push_back(j<a[i]?1:j<a[i]+c[i]?2:0);
        }
        int v=cls.size();vector<Bits> g(v);
        for(int i=0;i<v;i++)for(int j=i+1;j<v;j++){
            bool edge=(i==0&&j==1)||(i<2&&j>=2&&color[j]==i+1);
            if(i>=2 && (!color[i]||color[i]!=color[j])){
                int d=(cls[j]-cls[i]+h)%h;edge=(k<=d&&d<2*k);
            }
            if(edge){g[i]|=Bits(1)<<j;g[j]|=Bits(1)<<i;}
        }
        int loss=0;for(auto m:g){assert(popcount(m)<=20);loss+=20-popcount(m);}assert(loss==D);
        for(int i=0;i<v;i++)for(int j=0;j<i;j++){
            if(g[i]>>j&1){assert(!(g[i]&g[j]));}
            else if(!(g[i]&g[j]))return;
        }
        maximal++;if(is_cyclic(g)){cyclic++;return;}
        if(other++<2){cout<<"exception "<<k<<" colors";for(int j=0;j<h;j++)cout<<" "<<a[j]<<","<<c[j];cout<<endl;}
    }
    void run(){
        h=3*k-1;room=6;D=10;base=0;for(int i=0;i<h;i++)base+=b[i]*e[i];adj.resize(h);
        for(int i=0;i<h;i++)for(int j=k;j<2*k;j++)adj[i].push_back((i+j)%h);
        generate(0,0);
        for(int r=0;r<=room;r++)for(int len=19-D;len<=19;len++){
            int len2=38-D+r-len;if(len2<len||len2>19)continue;
            for(int j1=0;j1<50;j1++){
                int j2=r-base+38-j1;
                if(j2<0||j2>=50)continue;
                for(const auto& a:colors[len][j1])for(const auto& c:colors[len2][j2]){
                int df=a.loss+c.loss;
                for(int j=0;j<h&&df<=r;j++){
                    int left=b[j]-a.x[j]-c.x[j];if(left<0){df=r+1;break;}
                    df+=left*e[j];
                }
                if(df==r){pairs++;check(a.x,c.x);}}
            }
        }
    }
};
int main(int argc,char**argv){
    if(argc!=3&&argc!=5)return 2;
    ifstream inp(argv[1]);if(!inp)return 3;int n=stoi(argv[2]),k,idx=0;long long pairs=0,maximal=0,cyclic=0;
    while(inp>>k){Search s;s.k=k;s.n=n;int h=3*k-1;
        for(int j=0;j<h;j++)inp>>s.e[j];for(int j=0;j<h;j++)inp>>s.b[j];
        if(argc==5&&(idx<stoi(argv[3])||idx>=stoi(argv[4]))){idx++;continue;}s.run();pairs+=s.pairs;maximal+=s.maximal;cyclic+=s.cyclic;
        cout<<++idx<<" k "<<k<<" single "<<s.one<<" pairs "<<s.pairs<<" maximal "<<s.maximal<<" cyclic "<<s.cyclic<<" other "<<s.other<<endl;
    }
    cout<<"complete models "<<idx<<" pairs "<<pairs<<" maximal "<<maximal<<" cyclic "<<cyclic<<endl;
}
