// Replay labelled low-degree inventory prices directly from the 16-cell row arrays.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using I=int64_t;
using Four=array<int,4>;
struct Link {int degree,weight;vector<int> ports;};
struct Row {Four ports,grades;int deficit;array<int,6> pairWords{};auto operator<=>(const Row&) const = default;};
int main(int argc,char**argv){
    assert(argc==6||argc==7);bool balanced=argc==7;
    bool pairCapacity=balanced && string(argv[6])=="--pair-capacity";
    if(balanced)assert(pairCapacity||string(argv[6])=="--balanced");
    ifstream tf(argv[1]),cf(argv[2],ios::binary),hf(argv[3]),pf(argv[5]);
    assert(tf&&cf&&hf&&pf);string prefix=argv[4];map<Four,int> token;
    Four t;while(tf>>t[0]>>t[1]>>t[2]>>t[3]){int id=token.size();assert(token.emplace(t,id).second);}
    set<Row> domain;array<uint8_t,16> c;
    while(cf.read(reinterpret_cast<char*>(c.data()),16)){
        Row r{};r.deficit=20-c[0];for(int j=0;j<4;++j)for(int m=0;m<16;++m)if(m&(1<<j))r.grades[j]+=c[m];
        for(int j=0;j<4;++j){
            array<int,3> a{};int k=0;
            for(int y=0;y<4;++y)if(y!=j){int b=c[(1<<y)|(1<<j)]+4*c[15^(1<<y)];
                a[k++]=b+(r.grades[j]==8?8*r.grades[y]:0);}
            sort(a.begin(),a.end());
            if(r.grades[j]==8){int key=8;for(int x:a)key=256*key+x;r.ports[j]=key;}
            else r.ports[j]=token.at({r.grades[j],a[0],a[1],a[2]});
        }
        if(pairCapacity){
            int k=0;
            for(int x=0;x<4;++x)for(int y=x+1;y<4;++y){
                int both=(1<<x)|(1<<y);
                int co=c[15]+c[both];
                for(int z=0;z<4;++z)if(z!=x && z!=y)co+=c[both|(1<<z)];
                assert(co>=1&&co<=6);
                int smaller=min(r.grades[x],r.grades[y])-8,larger=max(r.grades[x],r.grades[y])-8;
                r.pairWords[k++]=8*(9*smaller+larger)+co;
            }
            sort(r.pairWords.begin(),r.pairWords.end());
        }
        sort(r.grades.begin(),r.grades.end());sort(r.ports.begin(),r.ports.end());domain.insert(r);
    }
    struct Price{map<int,I> token;array<I,14> extra;};map<int,Price> prices;
    int id,n;while(pf>>id>>n){auto& a=prices[id];for(int i=0;i<n;++i){int k;I v;pf>>k>>v;a.token[k]=v;}for(I&v:a.extra)assert(pf>>v);}
    int closed=0,open=0;string line;
    while(getline(hf,line)){
        istringstream hline(line);array<int,9> H;hline>>id;for(int&v:H)hline>>v;
        ifstream f(prefix+to_string(id)+".txt");assert(f);vector<Link> ls;
        while(getline(f,line)){istringstream w(line);Link z;w>>z.degree>>z.weight;int k;while(w>>k)z.ports.push_back(k);
            assert(int(z.ports.size())==z.degree);ls.push_back(move(z));}
        vector<Row> rs;for(auto&r:domain){array<int,9> counts{};bool ok=true;
            for(int d:r.grades)if(++counts[d-8]>H[d-8])ok=false;if(ok)rs.push_back(r);}
        int teto;bool missing=false;
        while(true){
            set<int> keys;for(auto&r:rs)keys.insert(r.ports.begin(),r.ports.end());
            erase_if(ls,[&](auto& l){return any_of(l.ports.begin(),l.ports.end(),[&](int k){return !keys.count(k);});});
            array<int,9> mx{};mx.fill(-10000);for(auto& l:ls)mx[l.degree-8]=max(mx[l.degree-8],l.weight);
            teto=0;for(int k=0;k<9;++k){teto+=H[k]*mx[k];if(H[k]&&mx[k]==-10000)missing=true;}
            if(missing||teto<12492)break;
            erase_if(ls,[&](auto&l){return teto-mx[l.degree-8]+l.weight<12492;});
            keys.clear();for(auto&l:ls)keys.insert(l.ports.begin(),l.ports.end());
            auto old=rs.size();erase_if(rs,[&](auto&r){return any_of(r.ports.begin(),r.ports.end(),[&](int k){return !keys.count(k);});});
            if(old==rs.size())break;
        }
        if(missing||teto<12492||rs.empty()){++closed;cout<<id<<" scalar "<<teto<<" missing "<<missing<<endl;continue;}
        if(!prices.count(id)){++open;cout<<id<<" no signed vector"<<endl;continue;}
        auto const& price=prices.at(id);auto p=price.extra;
        assert((balanced||p[10]<=0)&&p[11]<=0&&p[12]>=0&&p[13]<=0);
        array<I,10> small{};small.fill(I(1)<<60);
        for(auto&l:ls){int k=l.degree-8;I s=p[k]+p[10]*l.weight;for(int a:l.ports)s+=price.token.at(a);small[k]=min(small[k],s);}
        for(auto&r:rs){I s=p[9]+p[11]*(r.deficit>=2)+p[12]*r.deficit+p[13]*(r.deficit==0);
            if(balanced)s-=6*r.deficit*p[10];
            if(pairCapacity)for(int word:r.pairWords){
                int co=word%8;
                assert(60%co==0);
                s+=price.token.at(-1-word/8)*(60/co);
            }
            for(int a:r.ports)s-=price.token.at(a);small[9]=min(small[9],s);}
        I bound=(balanced?12432:12492)*p[10]+p[11]+(balanced?26:34)*p[12]
                +(balanced?31:23)*p[13]+56*(p[9]-small[9]);
        if(pairCapacity)for(auto [tag,v]:price.token)if(tag<0){
            int key=-1-tag,a=key/9,b=key%9;
            assert(0<=a&&a<=b&&b<=8&&v>=0);
            int capacity=a==b?H[a]*(H[a]-1)/2:H[a]*H[b];
            bound+=60*capacity*v;
        }
        for(int k=0;k<9;++k)if(H[k]){assert(small[k]<(I(1)<<60));bound+=H[k]*(p[k]-small[k]);}
        assert(bound<0);cout<<id<<" strict "<<bound<<endl;++closed;
    }
    cout<<"closed "<<closed<<" open "<<open<<endl;
}
