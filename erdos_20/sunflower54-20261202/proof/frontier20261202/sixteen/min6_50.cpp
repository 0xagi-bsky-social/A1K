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
using namespace std;using V=vector<int>;
int tok(int d,array<int,3>a){sort(a.begin(),a.end());assert(a[0]>=0&&a[2]<=7);return ((d*8+a[0])*8+a[1])*8+a[2];}
int main(int argc,char**argv){
    assert(argc==4);ifstream all(argv[1]),cells(argv[2],ios::binary);string dir=argv[3];assert(all&&cells);string line;int index[21]{};
    set<int> seven{76,78,84,88,112,113,116,132,462,465,466,467,469,479,491,503,514,515,519,523,525,532,539,549,625,649,740,747,785,787,798,818,824,830,831,839,853,893,1010,1011,1013,1018,1557,1678,1767,2347,2348,2352,2774,3078};set<V> stars;map<array<int,4>,int> rows;
    while(getline(all,line)){istringstream in(line);int d;in>>d;int id=index[d]++;if(d!=6&&d!=7&&d!=14&&d!=15&&d!=16)continue;V K(d);int support=0;
        for(int&t:K){in>>t;support|=t;}int span=bit_width(unsigned(support));
        if(span>17||(d==6&&id!=231)||(d==7&&(!seven.count(id)||span>11))||(d==16&&id!=31&&id!=32))continue;
        int w=0;V word;for(int t:K){array<int,3>tag{};int n=0;for(int r=t;r;r&=r-1){int b=r&-r;for(int f:K)if(t!=f){int m=t&f;tag[n]+=(m==b)+4*(m==(t^b));}++n;}
            w+=3*d;for(int f:K)w+=3*!(t&f)-(popcount(unsigned(t&f))==2);
            word.push_back(tok(d,tag));}
        sort(word.begin(),word.end());V s{d,d==16?id:-1,w};s.insert(s.end(),word.begin(),word.end());stars.insert(s);
    }
    array<unsigned char,16> c;while(cells.read((char*)c.data(),16)){if(c[0]>19)continue;array<int,4>d{},ids{};
        for(int i=0;i<4;i++)for(int m=0;m<16;m++)if(m>>i&1)d[i]+=c[m];bool ok=true;
        for(int i=0;i<4;i++){ok&=(d[i]==6||d[i]==7||d[i]==14||d[i]==15||d[i]==16);int loss=2*c[0];array<int,3>tag{};int n=0;
            for(int j=0;j<4;j++)if(j!=i){int bits=(1<<i)|(1<<j),co=0;for(int m=0;m<16;m++)if((m&bits)==bits)co+=c[m];
                if(d[i]+d[j]<max(19,16+co))ok=false;loss+=c[1<<j];tag[n++]=c[bits]+4*c[15^(1<<j)];}if(loss>60||(d[i]<=7&&loss>59))ok=false;ids[i]=tok(d[i],tag);}
        if(!ok||count(d.begin(),d.end(),14)>1||count(d.begin(),d.end(),16)>1||(count(d.begin(),d.end(),7)&&count(d.begin(),d.end(),16)))continue;
        sort(ids.begin(),ids.end());auto [it,newrow]=rows.emplace(ids,19-c[0]);assert(it->second==19-c[0]);
    }
    ofstream fs(dir+"/min6_50_stars.txt"),fr(dir+"/min6_50_rows.txt");
    for(const auto&s:stars){for(int v:s)fs<<v<<' ';fs<<'\n';}for(auto [r,c]:rows){fr<<c;for(int v:r)fr<<' '<<v;fr<<'\n';}
    cout<<stars.size()<<" star-token vectors "<<rows.size()<<" row-token vectors"<<endl;
}
