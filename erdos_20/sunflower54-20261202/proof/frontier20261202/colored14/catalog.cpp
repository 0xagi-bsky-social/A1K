// Build full-star columns after physically assigning a degree class to every satellite.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using Triple=array<int,3>;
using Col=array<uint16_t,16>;
struct Hash {
    size_t operator()(Col const& c)const{
        uint64_t h=1469598103934665603ull;
        for(auto v:c){h^=v;h*=1099511628211ull;}return h;
    }
};
int color(int d){return d==14?1:(d<=12?2:0);}
int key(int degree,Triple tags,Triple colors){
    for(int k=0;k<3;k++)tags[k]=3*tags[k]+colors[k];
    sort(tags.begin(),tags.end());
    return (((degree*32)+tags[0])*32+tags[1])*32+tags[2];
}
struct Edge {Triple sites,tags;array<int,64> words{};};
int main(int argc,char**argv){
    assert(argc==6);
    ifstream cells(argv[1],ios::binary),links(argv[2]);assert(cells&&links);
    string prefix=argv[3];int cap=stoi(argv[4]);string digits=argv[5];
    array<int,15> freq{};istringstream vals(digits);for(int i=9;i<=14;i++)assert(bool(vals>>freq[i]));
    assert(accumulate(freq.begin(),freq.end(),0)==17);
    int degreeSum=0;for(int d=9;d<=14;d++)degreeSum+=d*freq[d];assert(degreeSum==220);
    map<int,int> ids;set<array<int,5>> rows;
    array<unsigned char,16> cell;
    while(cells.read(reinterpret_cast<char*>(cell.data()),16)){
        assert(cell[0]<=19);array<int,4>d{};array<int,15> used{};bool ok=true;
        for(int i=0;i<4;i++){
            for(int mask=0;mask<16;mask++)if((mask>>i)&1)d[i]+=cell[mask];
            assert(9<=d[i]&&d[i]<=14);if(++used[d[i]]>freq[d[i]])ok=false;
        }
        for(int i=0;i<4;i++)for(int j=0;j<i;j++){
            int co=0,m=(1<<i)|(1<<j);
            for(int a=0;a<16;a++)if((a&m)==m)co+=cell[a];
            if(d[i]+d[j]<max(19,16+co)||(d[i]==14&&d[j]==14&&co>cap))ok=false;
        }
        if(!ok)continue;
        array<int,5> row;row[4]=19-cell[0];
        for(int i=0;i<4;i++){
            Triple tags,colors;int n=0;
            for(int j=0;j<4;j++)if(i!=j){tags[n]=cell[(1<<i)|(1<<j)]+4*cell[15^(1<<j)];colors[n++]=color(d[j]);}
            int w=key(d[i],tags,colors);if(!ids.count(w))ids[w]=int(ids.size())+1;
            row[i]=ids[w];
        }
        sort(row.begin(),row.begin()+4);rows.insert(row);
    }
    assert(ids.size()<65535);ofstream rowFile(prefix+".rows");
    for(auto r:rows){for(int w:r)rowFile<<w<<' ';rowFile<<'\n';}
    ofstream tokenFile(prefix+".tokens");for(auto [k,i]:ids)tokenFile<<i<<' '<<k<<'\n';
    cout<<"corner words "<<ids.size()<<" row types "<<rows.size()<<endl;
    const int maxima[]={0,0,0,0,0,0,0,0,0,359,442,533,636,741,858};
    int total=0;for(int d=9;d<=14;d++)total+=freq[d]*maxima[d];
    ofstream out(prefix+".stars",ios::binary);unordered_set<Col,Hash> columns;
    for(int d=9;d<=14;d++)if(freq[d]){
        links.clear();links.seekg(0);int count=0,viable=0;uint64_t visits=0;
        for(string l;getline(links,l);){
            istringstream in(l);int grade;in>>grade;if(grade!=d)continue;
            vector<int>K(d);int used=0;array<int,16> hits{};
            for(int& t:K){in>>t;used|=t;}if(bit_width(unsigned(used))>16)continue;
            int weight=3*d*d;for(int t:K)for(int u:K)weight+=3*int(!(t&u))-int(popcount(unsigned(t&u))==2);
            if(total-maxima[d]+weight<12228)continue;
            vector<Edge>E;
            for(int t:K){Edge e;int j=0;
                for(int v=t;v;v&=v-1){
                    int b=v&-v,a=countr_zero(unsigned(b)),tag=0;
                    for(int u:K)if(u!=t)tag+=int((u&t)==b)+4*int((u&t)==(t^b));
                    e.sites[j]=a;e.tags[j++]=tag;++hits[a];}
                for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){
                    auto it=ids.find(key(d,e.tags,{a,b,c}));if(it==ids.end())continue;
                    int x=a+4*b+16*c;e.words[x]=it->second;
                    for(int mask=1;mask<8;mask++){
                        int pr=(mask&1?3:a)+4*(mask&2?3:b)+16*(mask&4?3:c);e.words[pr]=1;
                    }
                }E.push_back(e);
            }
            array<int,3> available{};for(int x=9;x<=14;x++)available[color(x)]+=freq[x];
            --available[color(d)];
            vector<int> order;for(int i=0;i<16;i++)if(hits[i])order.push_back(i);
            sort(order.begin(),order.end(),[&](int a,int b){return hits[a]>hits[b];});
            array<vector<int>,16> incident;for(int k=0;k<d;k++)for(int a:E[k].sites)incident[a].push_back(k);
            array<int,16> colors;colors.fill(3);bool worked=false;
            auto visit=[&](auto&& self,int depth)->void{
                ++visits;
                if(depth==int(order.size())){
                    Col col{};col[0]=d;col[1]=weight;
                    for(int k=0;k<d;k++){auto&e=E[k];col[2+k]=e.words[colors[e.sites[0]]+4*colors[e.sites[1]]+16*colors[e.sites[2]]];assert(col[2+k]);}
                    sort(col.begin()+2,col.begin()+2+d);if(columns.insert(col).second)out.write(reinterpret_cast<char*>(col.data()),sizeof(col));worked=true;return;
                }
                int i=order[depth];for(int c=0;c<3;c++){
                    if(!available[c]||(d==14&&c==1&&hits[i]>cap))continue;
                    colors[i]=c;bool valid=true;
                    for(int k:incident[i]){auto&e=E[k];if(!e.words[colors[e.sites[0]]+4*colors[e.sites[1]]+16*colors[e.sites[2]]]){valid=false;break;}}
                    if(valid){--available[c];self(self,depth+1);++available[c];}
                }colors[i]=3;
            };
            visit(visit,0);++count;viable+=worked;
        }
        cout<<"degree "<<d<<" input links "<<count<<" viable "<<viable<<" search nodes "<<visits<<" unique columns "<<columns.size()<<endl;columns.clear();
    }
}
