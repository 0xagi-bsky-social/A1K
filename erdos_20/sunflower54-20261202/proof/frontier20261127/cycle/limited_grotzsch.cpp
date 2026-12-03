// Price every exceptional-neighborhood multiset relative to an induced Groetzsch graph.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
constexpr int h=11;
using V=array<int,h>;
struct Test{
    int n,budget,floor; V mask{},w{},e{},count{}; array<V,h> inv{};
    vector<pair<int,int>> options; vector<int> exceptional;
    long long defect=0,total=0,valid=0,remain=0;int best=100;
    void evaluate(int used){
        total++;V b{},d{},ordinary{};
        for(int i=0;i<h;i++)d[i]=floor-e[i]-count[i];
        for(int i=0;i<h;i++){int v=0;for(int j=0;j<h;j++)v+=inv[i][j]*d[j];if(v<10||v%10)return;b[i]=v/10;}
        valid++;int deficit=used;
        for(int i=0;i<h;i++){
            for(int j=0;j<h;j++)if(mask[i]>>j&1)ordinary[i]+=b[j];
            for(int m:exceptional)ordinary[i]+=!(m&mask[i]);
            deficit+=(b[i]-1)*max(0,floor-ordinary[i]);
        }
        for(int i=0;i<(int)exceptional.size();i++){
            int m=exceptional[i],degree=0;
            for(int j=0;j<h;j++)if(!(m&mask[j]))degree+=b[j]-(!(m>>j&1));
            for(int j=0;j<(int)exceptional.size();j++)if(i!=j&&!(m&exceptional[j]))degree++;
            deficit+=max(0,floor-degree);
        }
        if(deficit<best)best=deficit;
        if(deficit<=budget)remain++;
    }
    void choose(int start,int gap,int used){
        if(!gap){evaluate(used);return;}
        for(int j=start;j<(int)options.size()&&options[j].first<=gap;j++){
            auto [v,m]=options[j];exceptional.push_back(m);
            for(int i=0;i<h;i++)count[i]+=m>>i&1;
            choose(j,gap-v,used);
            for(int i=0;i<h;i++)count[i]-=m>>i&1;
            exceptional.pop_back();
        }
    }
    void deficits(int j,int used,int sum){
        if(j==h){
            int gap=sum-(29*floor-10*n);
            if(gap>=0){defect++;choose(0,gap,used);}return;
        }
        for(int v=floor-20;v<=budget-used;v++){e[j]=v;deficits(j+1,used+max(0,v),sum+w[j]*v);}
    }
    void run(){
        for(int& v:mask)cin>>v;
        for(int i=0;i<h;i++)for(int& v:inv[i]){cin>>v;w[i]+=v;}
        for(int i=0;i<h;i++)for(int j=0;j<h;j++){int v=0;for(int a=0;a<h;a++)if(mask[i]>>a&1)v+=inv[a][j];assert(v==10*(i==j));}
        for(int m=0;m<(1<<h);m++){
            bool independent=true;int cost=10;
            for(int i=0;i<h;i++)if(m>>i&1){cost-=w[i];independent&=!(m&mask[i]);}
            if(!independent)continue;
            assert(cost>=0);if(!cost){assert(find(mask.begin(),mask.end(),m)!=mask.end());continue;}
            options.emplace_back(cost,m);
        }
        sort(options.begin(),options.end());deficits(0,0,0);
        cout<<"N "<<n<<" deficit budget "<<budget<<" representative vectors "<<defect<<" exceptional multisets "<<total<<" positive integral sizes "<<valid<<" minimum deficit "<<best<<" open "<<remain<<endl;
    }
};
int main(int argc,char**argv){if(argc!=4)return 2;Test test{stoi(argv[1]),stoi(argv[2]),stoi(argv[3])};test.run();}
