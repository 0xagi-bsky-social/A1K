// Prove lower bounds for the maximum degree on selected vertices of a rooted fourteen-link.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using Triple=array<int,3>;
struct Table { array<array<unsigned char,64>,64> possible{}; };
struct Face {Triple site,table;};
int code(Triple a){return (a[0]*8+a[1])*8+a[2];}
int main(int argc,char**argv){
    assert(argc==5);int v=stoi(argv[1]);ifstream input(argv[2],ios::binary),links(argv[3]);ofstream out(argv[4]);assert(input&&links&&out);
    array<uint8_t,16> c;map<int,set<Triple>> records;array<Table,512> bank{};
    while(input.read(reinterpret_cast<char*>(c.data()),16)){
        array<int,4>d{};for(int i=0;i<4;++i)for(int m=0;m<16;m++)if(m>>i&1)d[i]+=c[m];
        bool ok=true;for(int i=0;i<4;++i)for(int j=0;j<i;++j){
            int mask=(1<<i)|(1<<j),co=0;for(int m=0;m<16;m++)if((m&mask)==mask)co+=c[m];
            if(d[i]+d[j]<max(19,16+co))ok=false;
        }
        if(!ok)continue;
        array<int,4> a{0,1,2,3};
        do{if(d[a[3]]!=14)continue;Triple t,h;for(int i=0;i<3;i++){
            t[i]=c[(1<<a[3])|(1<<a[i])]+4*c[15^(1<<a[i])];h[i]=d[a[i]]-9;assert(0<=h[i]&&h[i]<6);}
            records[code(t)].insert(h);
        }while(next_permutation(a.begin(),a.end()));
    }
    for(auto& [id,grades]:records){
        auto &m=bank[id].possible;
        for(auto h:grades)m[1<<h[0]][1<<h[1]]|=1<<h[2];
        for(int a=1;a<64;a++)for(int b=1;b<64;b++){
            if(a&(a-1))m[a][b]=m[a&(a-1)][b]|m[a&-a][b];
            else if(b&(b-1))m[a][b]=m[a][b&(b-1)]|m[a][b&-b];
        }
    }
    const int maxW[6]={359,442,533,636,741,858};int index=0;
    for(string line;getline(links,line);){
        istringstream in(line);int d;in>>d;if(d!=14)continue;
        vector<int>K(d);int support=0;for(auto& x:K){in>>x;support|=x;}
        int root=index++; if(bit_width(unsigned(support))>=v)continue;
        int weight=3*d*d;for(int x:K)for(int y:K)weight+=3*int((x&y)==0)-int(popcount(unsigned(x&y))==2);
        array<int,17> multiplicity{};vector<Face> faces;
        for(int edge:K){
            Triple coord,t,idx;int n=0;
            for(int m=edge;m;m&=m-1){
                int b=m&-m;int s=0;for(int r:K)if(r!=edge)s+=int((r&edge)==b)+4*int((r&edge)==(edge^b));
                coord[n]=countr_zero(unsigned(b));++multiplicity[coord[n]];t[n++]=s;
            }
            for(int j=0;j<3;++j)idx[j]=code({t[(j+1)%3],t[(j+2)%3],t[j]});
            faces.push_back({coord,idx});
        }
        auto impossible=[&](int high,int mask){
            array<int,17> a; a.fill(63);
            for(int i=0;i<v-1;i++)if(mask>>i&1)a[i]=(1<<(high-9))-1;
            bool changed=true;
            while(changed){
                changed=false;
                for(auto f:faces)for(int j=0;j<3;j++){
                    int k=f.site[j],q=a[k]&bank[f.table[j]].possible[a[f.site[(j+1)%3]]][a[f.site[(j+2)%3]]];
                    if(!q)return true;if(q!=a[k]){a[k]=q;changed=true;}
                }
                int lo=14,hi=14,hmax=1;
                for(int i=0;i<v-1;++i){
                    lo+=9+countr_zero(unsigned(a[i]));hi+=8+bit_width(unsigned(a[i]));hmax+=a[i]==32;
                }
                if(lo>220||hi<220||(v==18&&hmax>9))return true;
                for(int i=0;i<v-1;++i){
                    int cut=0,small=9+countr_zero(unsigned(a[i])),big=8+bit_width(unsigned(a[i]));
                    for(int b=a[i];b;b&=b-1){
                        int j=9+countr_zero(unsigned(b));
                        if(lo-small+j>220||hi-big+j<220||(v==18&&hmax==9&&a[i]!=32&&j==14))cut|=b&-b;
                    }
                    if(cut){a[i]^=cut;if(!a[i])return true;changed=true;}
                }
            }
            for(int slope:{78,86,94,100,106,112,118}){
                int upper=weight+(220-14)*slope;
                for(int i=0;i<v-1;++i){
                    int best=-100000;
                    for(int b=a[i];b;b&=b-1){int k=countr_zero(unsigned(b));
                        best=max(best,(k==5?weight:maxW[k])-slope*(9+k));}
                    upper+=best;
                }
                if(upper<11952)return true;
            }
            return false;
        };
        if(impossible(12,0)){out<<root<<" 0 0\n";cout<<root<<" impossible at initial root\n";continue;}
        set<int> candidates(K.begin(),K.end());
        for(int x=support;x;x&=x-1){
            int b=x&-x;candidates.insert(b);
            for(int y=x&(x-1);y;y&=y-1)candidates.insert(b|(y&-y));
        }
        for(int c=1;c<=6;c++){int m=0;for(int i=0;i<v-1;++i)if(multiplicity[i]>=c)m|=1<<i;if(m)candidates.insert(m);}
        int best=0,count=0;
        for(int e=12;e<=14;e++){
            vector<int> proven;
            for(int mask:candidates)if(none_of(proven.begin(),proven.end(),[&](int m){return (mask&m)==m;})&&impossible(e,mask)){
                proven.push_back(mask);out<<root<<' '<<e<<' '<<mask<<'\n';best=e;++count;
            }
        }
        assert(best>=12);cout<<root<<" choices "<<count<<" best "<<best<<'\n';
    }
    assert(index==200);
}
