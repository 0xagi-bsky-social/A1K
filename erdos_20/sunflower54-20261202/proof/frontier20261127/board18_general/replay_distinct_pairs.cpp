#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using Weight=long long;
using Row=array<int,4>;
struct Star { int d, w; vector<int> corners; };
struct PricedRow { Row symbols; Weight charge; };
int main(int argc,char**argv) {
    if(argc!=5&&argc!=8&&argc!=9) return 2;
    int marked=argc>=8?stoi(argv[5]):0,highMarker=argc==9?stoi(argv[8]):marked;
    ifstream certificate(argv[1]), tokenFile(argv[2]), rowFile(argv[3]), starFile(argv[4]);
    if(!certificate || !tokenFile || !rowFile || !starFile) return 3;
    array<int,16> q{};for(int i=8;i<=15;i++)certificate>>q[i];
    int gain,scale,n,k,reciprocal; certificate>>gain>>scale>>n>>k>>reciprocal;
    vector<int> degree;string line;
    while(getline(tokenFile,line)){istringstream ss(line);int d; if(ss>>d)degree.push_back(d);}
    unordered_map<int,Weight> prices;for(int i=0;i<n;i++){int j;Weight z;certificate>>j>>z;prices[j]=z;}
    auto grade=[&](int v){return v<int(degree.size())?degree.at(v):v/(128*128*128);};
    array<array<Weight,16>,16> penalty{};Weight limit=0;
    for(int i=0;i<k;i++){int a,b;Weight z;certificate>>a>>b>>z;assert(z>=0);
        int maxCodegree=0;for(int t:{20,21,21,21,22,23})maxCodegree+=a+b>=t;
        Weight pairs=(a==b)?q[a]*(q[a]-1)/2:q[a]*q[b];
        limit+=z*pairs*(reciprocal?60:maxCodegree);penalty[a][b]=penalty[b][a]=z;
    }
    assert(certificate);
    vector<PricedRow> rows;
    while(getline(rowFile,line)){istringstream ss(line);Row r,rich;for(int &i:r)ss>>i;
        array<int,16> degreeCount{};bool fits=true;
        for(int x:r){int d=degree.at(x); if(d<8 || d>15 || ++degreeCount[d]>q[d]) fits=false;}
        if(!fits)continue;
        for(int&i:rich)ss>>i;assert(ss);
        Weight charge=0;
        if(reciprocal){
          for(int i=0;i<4;i++){int value=rich[i],totalTriples=0;array<int,3> ports;
             for(int& term:ports){term=value%128;value/=128;totalTriples+=(term%8)/4;}
             assert(value==degree.at(r[i]));
             for(int term:ports){int port=term%8,d=term/8,c=1+(port%4)+totalTriples-port/4;
                assert(c>=1 && c<=6);charge+=penalty[value][d]*(60/c);}
          }
          assert(charge%2==0);charge/=2;
        }else for(int i=0;i<4;i++)for(int j=0;j<i;j++)charge+=penalty[degree.at(r[i])][degree.at(r[j])];
        if(marked){
            for(int a=0;a<4;a++){int d=degree.at(r[a]);if(d==marked){r[a]=rich[a];continue;}if(d!=15)continue;
               array<int,3> low;int obj=rich[a];for(int&z:low){int word=obj%128;obj/=128;z=(word%8)+8*(word/8==highMarker);}
               sort(low.begin(),low.end());int out=15;for(int z:low)out=128*out+z;r[a]=out;}}
        rows.push_back({r,charge});
    }
    vector<Star> stars;
    while(getline(starFile,line)){istringstream ss(line);Star s;ss>>s.d>>s.w;
        if(!q.at(s.d)||(marked&&(s.d==marked||s.d==15)))continue;for(int j;ss>>j;)s.corners.push_back(j);
        assert((int)s.corners.size()==s.d);stars.push_back(s);
    }
    if(marked)for(int idx:{6,7}){ifstream source(argv[idx]);assert(source);
        while(getline(source,line)){istringstream ss(line);Star s;ss>>s.d>>s.w;for(int j;ss>>j;)s.corners.push_back(j);
           assert((int)s.corners.size()==s.d);stars.push_back(s);}}
    bool changed=true;
    while(changed){
        size_t previous=stars.size()+rows.size();
        unordered_set<int> withRow,withStar;
        for(auto&r:rows)for(int t:r.symbols)withRow.insert(t);
        erase_if(stars,[&](const Star& s){return any_of(s.corners.begin(),s.corners.end(),[&](int j){return !withRow.contains(j);});});
        for(const auto&s:stars)for(int j:s.corners)withStar.insert(j);
        erase_if(rows,[&](const PricedRow&r){return any_of(r.symbols.begin(),r.symbols.end(),[&](int j){return !withStar.contains(j);});});
        changed=previous!=stars.size()+rows.size();
    }
    const Weight neg=numeric_limits<Weight>::lowest()/1024;
    array<Weight,16> starMax;starMax.fill(neg);
    for(auto&s:stars){Weight v=Weight(gain)*scale*s.w;for(int j:s.corners)v-=prices[j];starMax[s.d]=max(starMax[s.d],v);}
    Weight rowMax=neg;for(auto&r:rows){Weight v=-r.charge;for(int j:r.symbols)v+=prices[j];rowMax=max(rowMax,v);}
    bool absence=rows.empty();for(int j=8;j<=15;j++)if(q[j] && starMax[j]==neg)absence=true;
    if(absence){cout<<"empty supported class; strict 1\n";return 0;}
    Weight upper=limit+56*rowMax;
    for(int j=8;j<=15;j++)if(q[j])upper+=q[j]*starMax[j];
    Weight target=Weight(scale)*(gain<0?-(q[15]==4?12516:q[15]==5?12552:12636):gain*12492);
    cout<<"gain "<<gain<<" stars "<<stars.size()<<" rows "<<rows.size()<<" upper "<<upper<<" required "<<target<<" strict "<<(upper<target)<<'\n';
    return upper<target?0:1;
}
