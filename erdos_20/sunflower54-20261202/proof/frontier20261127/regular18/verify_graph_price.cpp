// Rebuild every admissible row by gluing an oriented (0,1) edge to an
// oriented (2,3) edge along the four cross-pair colors.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Tri=array<int,3>;using Quad=array<int,4>;
struct T {int degree=0,B=0;long long price=0;vector<Tri> sig;};
int main(int argc,char**argv){
    assert(argc==2);ifstream f(argv[1]);assert(f);
    int quota,scale,bonus,claimRows;
    long long claimed;
    f>>quota>>scale>>bonus>>claimed>>claimRows;assert(scale>0&&bonus>=0);
    array<int,14> ns{},U{};for(int&i:ns)f>>i;for(int&i:U)f>>i;
    int slack=inner_product(ns.begin(),ns.end(),U.begin(),-11928);assert(slack>=0);
    int n;f>>n;vector<T> types(n);array<long long,14> cap{};cap.fill(-1000000000000000LL);
    vector<int> weights(n,-100000);
    int live=0;
    for(int t=0;t<n;t++){
        int k;f>>types[t].degree>>types[t].B>>types[t].price>>k;
        for(int j=0;j<k;j++){Tri a;for(int&c:a)f>>c;types[t].sig.push_back(a);}
    }
    int stars;f>>stars;for(int j=0;j<stars;j++){
        int d,w;f>>d>>w;long long z=scale*1LL*w+bonus*(d==13&&w==741);
        for(int k=0;k<d;k++){int t;f>>t;assert(types[t].degree==d);z+=types[t].price;weights[t]=max(weights[t],w);}
        cap[d]=max(cap[d],z);
    }
    assert(f);string more;assert(!(f>>more));
    long long upper=-bonus;for(int i=0;i<=13;i++)upper+=ns[i]*cap[i];
    assert(upper==claimed);if(quota)assert(upper<1LL*quota*scale);
    using Token=pair<int,Tri>;vector<Token> oriented;
    for(int i=0;i<n;i++)if(weights[i]>-100000){
        live++;for(auto sig:types[i].sig)oriented.push_back({i,sig});
    }
    map<Quad,set<pair<int,int>>> opposites;
    for(auto&[c,x]:oriented)for(auto&[d,y]:oriented)if(c<=d&&x[2]==y[2])
        opposites[{x[0],y[0],x[1],y[1]}].insert({c,d});
    long long least=1LL<<62;set<Quad> unique;
    for(auto&[a,x]:oriented)for(auto&[b,y]:oriented)if(a<=b&&x[0]==y[0]){
        auto pos=opposites.find({x[1],x[2],y[1],y[2]});if(pos==opposites.end())continue;
        for(auto[c,d]:pos->second)if(b<=c){
            Quad row{a,b,c,d};array<int,14> use{};int score=0,loss=0;bool ok=true;long long total=0;
            for(int t:row){auto& T=types[t];int g=T.degree;
                if(++use[g]>ns[g]){ok=false;break;}score+=T.B;total+=T.price;loss+=U[g]-weights[t];}
            if(!ok||score%6||score<216||score>336||loss+max(0,score-264)>slack)continue;
            least=min(least,total);assert(total>=0);unique.insert(row);
        }
    }
    assert(int(unique.size())==claimRows);
    cout<<"checked stars "<<stars<<" corner types "<<live<<" independent rows "<<unique.size()
        <<" minimum row price "<<least<<" total upper numerator "<<upper<<" scale "<<scale
        <<" shortfall from replay threshold "<<1LL*quota*scale-upper<<endl;
}
