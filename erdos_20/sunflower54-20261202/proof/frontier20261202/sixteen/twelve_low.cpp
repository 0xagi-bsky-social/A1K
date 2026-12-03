// Check which full ordinary stars in a degree histogram can realize all their row-degree constraints.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using Tri=array<int,3>;using Deg=array<int,17>;
struct Row{Tri v;int tag;};
struct Rule{bool ok[17][17][17]{};};
struct Star{int d,id,mask,span,W;vector<Row> rows;int co[17]{};};
int main(int argc,char**argv){
    assert(argc==6);ifstream pat(argv[1]),dom(argv[2]),hists(argv[3]);ofstream out(argv[4]);int low=stoi(argv[5]);
    map<pair<int,int>,Rule> bank;int d;Tri a,b;
    while(pat>>d>>a[0]>>a[1]>>a[2]>>b[0]>>b[1]>>b[2]){
        int tag=64*a[0]+8*a[1]+a[2];bank[{d,tag}].ok[b[0]][b[1]][b[2]]=true;}
    map<int,int> ctr;vector<Star> stars;string line;
    while(getline(dom,line)){
        istringstream s(line);Star t{};s>>t.d>>t.mask;t.id=ctr[t.d]++;if(!t.mask||t.d<low)continue;
        vector<int>K(t.d);int used=0;for(int&r:K){s>>r;used|=r;}t.span=bit_width(unsigned(used));
        for(int e:K){
            int w=3*t.d;for(int f:K){int x=e&f;w+=x==0?3:popcount(unsigned(x))==2?-1:0;}t.W+=w;
            Row row{};int j=0;for(int z=e;z;z&=z-1){int x=z&-z;row.v[j++]=countr_zero(unsigned(x));++t.co[row.v[j-1]];
                int a=0;for(int f:K) a+=((e&f)==x)+4*((e&f)==(e^x));row.tag=8*row.tag+a;}t.rows.push_back(row);
        }
        stars.push_back(t);
    }
    int hid;while(hists>>hid){
        Deg ds;for(int&v:ds)hists>>v;map<int,int> maximum;map<int,int> kept;long long searched=0;
        for(const auto&t:stars){
            if(find(ds.begin(),ds.end(),t.d)==ds.end())continue;
            bool high=t.d>=12;int first=high?t.span:0,last=high?t.span+1:t.span;
            if(first>=17)continue;
            for(int p=first;p<last;p++)if(t.mask>>p&1){
                array<int,17> left{};for(int v:ds)left[v]++;left[t.d]--;left[16]=1;
                array<unsigned,17> initial{};for(int z=0;z<17;z++)for(int v=6;v<=16;v++)
                    if(left[v]&&((v==16)==(p==z))&&t.co[z]<=(t.d+v<19?0:min(6,t.d+v-16)))initial[z]|=1u<<v;
                int budget=2000;
                auto go=[&](auto&&self,array<unsigned,17> options)->bool{
                    if(--budget<0)return true;
                    bool changed=true;
                    while(changed){
                        changed=false;
                        for(unsigned x:options)if(!x)return false;
                        for(int v=6;v<=16;v++)if(left[v]){
                            unsigned bit=1u<<v;int fixed=0,can=0;
                            for(auto m:options){fixed+=m==bit;can+=bool(m&bit);}
                            if(fixed>left[v]||can<left[v])return false;
                            for(auto& m:options)if(m!=bit&&(m&bit)){
                                if(fixed==left[v]){m^=bit;changed=true;}
                                else if(can==left[v]){m=bit;changed=true;}
                            }
                        }
                        for(auto const& r:t.rows){
                            unsigned m[3]{};auto const& lookup=bank.at({t.d,r.tag});
                            for(unsigned x=options[r.v[0]];x;x&=x-1)for(unsigned y=options[r.v[1]];y;y&=y-1)for(unsigned z=options[r.v[2]];z;z&=z-1){
                                if(lookup.ok[countr_zero(x)][countr_zero(y)][countr_zero(z)]){
                                    m[0]|=x&-x;m[1]|=y&-y;m[2]|=z&-z;}
                            }
                            for(int j=0;j<3;j++){
                                if(!m[j])return false;auto& val=options[r.v[j]];changed|=val!=m[j];val=m[j];}
                        }
                    }
                    int pick=-1;for(int j=0;j<t.span;j++)if(popcount(options[j])>1)
                        if(pick<0||make_pair(popcount(options[j]),-t.co[j])<make_pair(popcount(options[pick]),-t.co[pick]))pick=j;
                    if(pick<0)return true;
                    // Try high assignments first, as relatively few high labels are present.
                    for(unsigned m=options[pick];m;m&=m-1){auto next=options;next[pick]=m&-m;if(self(self,next))return true;}
                    return false;
                };
                ++searched;if(go(go,initial)){out<<hid<<' '<<t.d<<' '<<t.id<<' '<<p<<' '<<t.W<<' '<<(budget<0)<<'\n';
                    maximum[t.d]=max(maximum[t.d],t.W);++kept[t.d];}
            }
        }
        out.flush();cout<<"hist "<<hid<<" marked tested "<<searched;
        for(auto [j,w]:maximum)cout<<" d"<<j<<'='<<w<<'/'<<kept[j];cout<<endl;
    }
}
