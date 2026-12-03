// Reconstruct the two-mark table directly from triple incidence and codegrees.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using Key=uint64_t;
using Table=unordered_map<Key,int>;
#ifndef CHECK_BOARD
#define CHECK_BOARD 16
#endif
constexpr int board=CHECK_BOARD;
Key mix(Key x){
    x+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
Key edge_term(int channel,int a,int b){
    if(b<a)swap(a,b);
    return mix(32+1024*channel+32*a+b);
}
struct Certified {array<int,3> value;bool seen=false;};
int main(int argc,char** argv){
    if(argc!=3&&argc!=4)return 2;
    ifstream input(argv[1]),certificate(argv[2]);if(!input||!certificate)return 2;
    array<array<Table,2>,21> table;
    array<array<unordered_map<Key,vector<Certified>>,2>,21> roles;
    if(argc==4){
        ifstream roleInput(argv[3]);if(!roleInput)return 2;
        int kind,d,w,a,b;Key key;
        while(roleInput>>kind>>key>>d>>w>>a>>b){
            if(kind<0||kind>1||d<1||d>20)return 9;
            roles[d][kind][key].push_back({{w,a,b},false});
        }
        if(!roleInput.eof())return 9;
    }
    long long physical=0,occurrences=0;
    string line;
    while(getline(input,line)){
        istringstream is(line);int d,t,used=0;is>>d;vector<unsigned> rows;
        for(;is>>t;){rows.push_back(t);used|=t;}
        if(int(rows.size())!=d||d<1||d>20)return 3;
        if(bit_width(unsigned(used))>=board)continue;
        ++physical;
        vector<array<int,3>> triples;
        int co[board][board]={},tri[board][board][board]={};
        for(unsigned row:rows){
            if(popcount(row)!=3)return 4;
            array<int,3> vs;int k=0;
            for(unsigned mask=row;mask;mask&=mask-1)vs[k++]=countr_zero(mask);
            triples.push_back(vs);
            for(int a:vs)for(int b:vs)if(a!=b){
                ++co[a][b];for(int c:vs)if(c!=a&&c!=b)tri[a][b][c]=1;
            }
        }
        int weight=3*d*d;
        for(int i=0;i<d;i++)for(int j=0;j<i;j++){
            int z=popcount(rows[i]&rows[j]);
            if(z==0)weight+=6;
            if(z==2)weight-=2;
        }
        int give[board]{};
        if(argc==4){
            int total=0;
            for(unsigned row:rows){
                int singleton=0,two=0;
                for(unsigned other:rows){int k=popcount(row&other);singleton+=k==0;two+=k==2;}
                int B=3*(d+singleton)-two;total+=B;
                for(int j=0;j<board;j++)if(row&(1u<<j))give[j]+=B;
            }
            if(weight!=total)return 10;
        }
        int span=bit_width(unsigned(used)),n=min(board-1,span+2);
        for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){
            int joint[board]={},left[board]={},right[board]={};
            Key together=0,l=0,r=0;
            for(int z=0;z<span;z++)if(z!=x&&z!=y){
                int a=co[x][z],b=co[y][z],m=tri[x][y][z];
                if(a+b){joint[z]=1+a+3*b+5*m;together+=mix(joint[z]);}
                if(a){left[z]=1+a+8*m;l+=mix(left[z]);}
                if(b){right[z]=1+b+8*m;r+=mix(right[z]);}
            }
            for(const auto& v:triples){
                int occupied=(1<<v[0])|(1<<v[1])|(1<<v[2]);
                bool hasX=(occupied>>x)&1,hasY=(occupied>>y)&1;
                if(hasX==hasY)continue;
                unsigned edge=occupied^(1u<<(hasX?x:y));
                int i=countr_zero(edge),j=bit_width(edge)-1;
                together+=edge_term(hasY,joint[i],joint[j]);
                if(hasX)l+=edge_term(0,left[i],left[j]);else r+=edge_term(0,right[i],right[j]);
            }
            Key separate=mix(l)+mix(7+r);
            if(argc==4){
                array<int,3> score{weight,give[x],give[y]};
                for(int k=0;k<2;k++){
                    auto& opts=roles[d][k][k?separate:together];bool covered=false;
                    for(auto& o:opts){auto a=o.value;
                        covered|=a[0]>=score[0]&&a[1]>=score[1]&&a[2]>=score[2];
                        if(a==score)o.seen=true;}
                    if(!covered)return 11;
                }
            }
            table[d][0][together]=max(table[d][0][together],weight);
            table[d][1][separate]=max(table[d][1][separate],weight);
            ++occurrences;
        }
    }
    long long checked=0;int kind,d,w;Key key;
    while(certificate>>kind>>key>>d>>w){
        if(!(0<=kind&&kind<2&&1<=d&&d<=20))return 5;
        auto& a=table[d][kind];auto it=a.find(key);
        if(it==a.end()||it->second!=w)return 6;
        a.erase(it);++checked;
    }
    if(!certificate.eof())return 7;
    for(auto& byDegree:table)for(auto& a:byDegree)if(!a.empty())return 8;
    cout<<"physical links fitting "<<board-1<<" ordinary labels "<<physical<<" ordered two-label presentations "<<occurrences<<" exact and coarse maxima reconciled "<<checked<<'\n';
    if(argc==4){
        int n=0;
        for(const auto& dd:roles)for(const auto& kk:dd)for(const auto& [k,opts]:kk)for(const auto& o:opts){
            if(!o.seen)return 12;
            for(const auto& p:opts)if(&o!=&p&&p.value[0]>=o.value[0]&&p.value[1]>=o.value[1]&&p.value[2]>=o.value[2])return 13;
            ++n;
        }
        cout<<"all presentations dominated, every Pareto triple witnessed, incomparable score triples "<<n<<'\n';
    }
}
