// Upper support for colored row counts and colored corner scores in physical point links.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;
using A=array<int,5>;
struct Bounds{int w=0;A maximum{},minimum{10000,10000,10000,10000,10000};};
int main(int argc,char**argv){
 assert(argc==6);int v=stoi(argv[1]),h=stoi(argv[2]),k=stoi(argv[3]);ifstream f(argv[4]);ofstream out(argv[5]);assert(f&&out);
 map<pair<int,A>,Bounds> bank;long long total=0;int roots=0;
 // Every actual spectrum in this board, without any incidence-token relaxation.
 int caps[]={359,442,533,636,741,858},low[6];fill(low,low+6,900);
 array<int,6>pp{};pp[5]=h;
 auto hist=[&](auto&&self,int t,int n,int sum)->void{
    if(t==5){if(n!=v-h||sum!=220-14*h)return;int W=0;for(int i=0;i<6;i++)W+=pp[i]*caps[i];
        if(W>=11952)for(int i=0;i<6;i++)if(pp[i])low[i]=min(low[i],caps[i]-(W-11952));return;}
    for(int a=0;a<=v-h-n;a++){if(t==0&&h<4&&a)break;pp[t]=a;self(self,t+1,n+a,sum+(9+t)*a);}
 };hist(hist,0,0,0);
 for(string l;getline(f,l);){istringstream in(l);int d,e;in>>d;if(d<9||d>14)continue;vector<int>K;unsigned supp=0;
     while(in>>e){K.push_back(e);supp|=e;}int n=bit_width(supp),root=d==14,w=0;if(n>=v)continue;
     array<int,18> row{},conflict{};vector<int>sc;
     for(int j=0;j<d;j++){int e=K[j],s=3*d;for(int t:K){if(!(e&t))s+=3;else if(popcount(unsigned(e&t))==2)s--;}
        w+=s;sc.push_back(s);for(int a=e;a;a&=a-1)row[countr_zero(unsigned(a))]|=1<<j;}
     if(w<low[d-9])continue;roots++;
     for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(popcount(unsigned(row[i]&row[j]))>k){conflict[i]|=1<<j;conflict[j]|=1<<i;}
     int eligible=0;for(int i=0;i<n;i++)if(!root||popcount(unsigned(row[i]))<=k)eligible|=1<<i;
     int need=h-root,free=v-1-n;
     array<vector<int>,2> sw;int half=7;
     for(int u=0;u<2;u++){int l=u*half,sz=min(half,max(0,d-l));sw[u].resize(1<<sz);for(int m=1;m<(1<<sz);m++)
       sw[u][m]=sw[u][m&(m-1)]+sc[l+countr_zero(unsigned(m))];}
     auto go=[&](auto&&self,int avail,int used,A masks)->void{
        if(used+free>=need){A counts{},sums{};for(int j=0;j<4;j++){
            counts[j+root]=popcount(unsigned(masks[j]));sums[j+root]=sw[0][masks[j]&127]+sw[1][masks[j]>>half];}
           // Outside this star exist only 55-d further members with h-marked incidence globally.
           int code=0;for(int j=2;j<5;j++)code+=j*(j-1)/2*counts[j];if(code<=k*h*(h-1)/2){
             ++total;auto &v=bank[{d,counts}];v.w=max(v.w,w);
             for(int j=0;j<5;j++){v.maximum[j]=max(v.maximum[j],sums[j]);v.minimum[j]=min(v.minimum[j],sums[j]);}
           }
        }
        if(used==need)return;
        while(avail){int b=avail&-avail,j=countr_zero(unsigned(b));avail^=b;if(used+1+popcount(unsigned(avail))+free<need)break;
            auto a=masks;int m=row[j];for(int t=3;t>=0;t--)a[t]=(a[t]&~m)|(t?(a[t-1]&m):0);
            self(self,avail&~conflict[j],used+1,a);
        }
     };go(go,eligible,0,A{(1<<d)-1,0,0,0,0});
 }
 for(auto&[key,val]:bank){out<<key.first<<' '<<val.w;for(int x:key.second)out<<' '<<x;for(int x:val.maximum)out<<' '<<x;for(int x:val.minimum)out<<' '<<x;out<<'\n';}
 cout<<"h "<<h<<" k "<<k<<" physical "<<roots<<" colorings "<<total<<" histogram rows "<<bank.size()<<" individual weight floors";
 for(int i:low)cout<<' '<<i;cout<<endl;
}
