#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using std::array;
using std::vector;
using I=int64_t;
struct Star{int d,sp;vector<int> ids;};
struct Row{array<uint16_t,4> ids; int dis,tri;array<int,11> mult{};};
int main(int argc,char**argv){
    if(argc!=4)return 2;
    std::ifstream token("tokens_19.txt"),cols("rows_19.bin",std::ios::binary),stars("stars_19.txt"),prices(argv[1]),tasks(argv[2]);
    if(!token||!cols||!stars||!prices||!tasks)return 2;
    int d,i,j,k;
    vector<int>D,H,E;
    while(token>>d>>i>>j>>k){D.push_back(d);H.push_back(i/4+j/4+k/4);E.push_back(i%4+j%4+k%4);}
    vector<Row> rows;Row r;
    while(cols.read(reinterpret_cast<char*>(r.ids.data()),8)){
        int dsum=0,h=0,e=0;r.mult={};
        for(auto t:r.ids){if(t>=D.size())return 3;dsum+=D[t];h+=H[t];e+=E[t];++r.mult[D[t]-6];}
        if(h%3||e%2)return 3;
        r.tri=h/3;r.dis=60+2*r.tri+e/2-dsum;
        if(r.dis<13||r.dis>20)return 3;rows.push_back(r);
    }
    vector<Star> list;std::string line;
    while(std::getline(stars,line)){std::istringstream in(line);int w;Star s;
        in>>s.d>>w>>s.sp;while(in>>i)s.ids.push_back(i);if(int(s.ids.size())!=s.d)return 3;list.push_back(s);}
    vector<vector<I>> sw,rw;vector<I> ceiling;
    while(std::getline(prices,line)){std::istringstream in(line);I y;vector<I> z;
        while(in>>y)z.push_back(y);if(z.size()!=D.size()+3)return 4;
        auto n=D.size();if(z[n]<0||z[n+1]<0||z[n+2]<0)return 4;
        for(I price:z)if(price < -1000000000000LL || price>1000000000000LL)return 4;
        ceiling.push_back(z[n]-1104*z[n+1]-72*z[n+2]);
        vector<I>a,b;for(auto &s:list){I sum=z[n]*s.sp;for(int t:s.ids)sum+=z[t];a.push_back(sum);}
        for(auto &m:rows){I sum=-z[n+1]*m.dis-z[n+2]*m.tri;for(auto t:m.ids)sum-=z[t];b.push_back(sum);}
        sw.push_back(std::move(a));rw.push_back(std::move(b));
    }
    int total=0,structural=0;I tight=INT64_MAX;
    while(std::getline(tasks,line)){
        std::istringstream in(line);array<int,11> counts{};int ray=0,num=0,inc=0;I lhs,rhs;
        for(int j=0;j<11;j++){if(!(in>>counts[j])||counts[j]<0)return 5;num+=counts[j];inc+=(j+6)*counts[j];}
        if(num!=19||inc!=228||!(in>>ray>>lhs>>rhs)||ray<0||ray>=int(sw.size()))return 5;
        vector<int>s,rs;for(int i=0;i<int(list.size());i++)if(counts[list[i].d-6])s.push_back(i);
        for(int i=0;i<int(rows.size());i++){
            bool ok=true;for(auto t:rows[i].ids)if(rows[i].mult[D[t]-6]>counts[D[t]-6])ok=false;
            if(ok)rs.push_back(i);
        }
        for(;;){
            vector<bool> granted(D.size(),false);for(int i:rs)for(auto t:rows[i].ids)granted[t]=true;
            std::erase_if(s,[&](int i){for(int t:list[i].ids)if(!granted[t])return true;return false;});
            std::fill(granted.begin(),granted.end(),false);for(int i:s)for(int t:list[i].ids)granted[t]=true;
            size_t n=rs.size();
            std::erase_if(rs,[&](int i){for(auto t:rows[i].ids)if(!granted[t])return true;return false;});
            if(rs.size()==n)break;
        }
        array<I,11> lo;lo.fill(INT64_MAX);for(int i:s)lo[list[i].d-6]=std::min(lo[list[i].d-6],sw[ray][i]);
        bool dead=rs.empty();I sum=0;
        for(int j=0;j<11;j++)if(counts[j]){
            if(lo[j]==INT64_MAX)dead=true;else sum+=counts[j]*lo[j];
        }
        if(dead){if(lhs!=1||rhs!=0)return 6;++structural;}
        else{
            I least=INT64_MAX;for(int i:rs)least=std::min(least,rw[ray][i]);sum+=57*least;
            if(sum!=lhs||rhs!=ceiling[ray]||sum<=rhs)return 6;tight=std::min(tight,sum-rhs);
        }
        ++total;
    }
    if(total!=std::stoi(argv[3]))return 7;
    std::cout<<"verified exact profiles "<<total<<" with "<<sw.size()<<" price vectors; unmatched required types "<<structural
             <<"; least strictly positive numerical margin "<<tight<<"\n";
}
