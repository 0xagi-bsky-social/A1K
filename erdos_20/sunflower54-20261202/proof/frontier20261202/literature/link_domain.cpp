// Construct the triple-link domain by arbitrary augmentation on a fixed support ceiling.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;
using Row=unsigned;
using Family=vector<Row>;
using Key=vector<unsigned>;
bool sunflower(Row a,Row b,Row c){return (a&b)==(a&c)&&(a&b)==(b&c);}
Key canonical(Family const& family){
    int k=int(family.size()),s=0;
    for(Row a:family)s=max(s,int(bit_width(a)));
    vector<int> point(s,0),row(k,0);
    for(int t=0;t<3;t++){
        map<vector<int>,int> rankPoint,rankRow;
        vector<vector<int>> p(s),r(k);
        for(int x=0;x<s;x++){
            for(int i=0;i<k;i++)if((family[i]>>x)&1)p[x].push_back(row[i]);
            sort(p[x].begin(),p[x].end());rankPoint.emplace(p[x],0);
        }
        int index=0;for(auto& [key,num]:rankPoint)num=index++;
        for(int x=0;x<s;x++)point[x]=rankPoint[p[x]];
        for(int i=0;i<k;i++){
            for(int x=0;x<s;x++)if(family[i]&(1u<<x))r[i].push_back(point[x]);
            sort(r[i].begin(),r[i].end());rankRow.emplace(r[i],0);
        }
        index=0;for(auto& [key,num]:rankRow)num=index++;
        for(int i=0;i<k;i++)row[i]=rankRow[r[i]];
    }
    vector<int> order(k);for(int i=0;i<k;i++)order[i]=i;
    sort(order.begin(),order.end(),[&](int a,int b){return pair(row[a],a)<pair(row[b],b);});
    Key best;
    auto visit=[&](auto&& self,int a)->void{
        if(a==k){
            Key list(s);
            for(int i=0;i<k;i++)for(Row m=family[order[i]];m;m&=m-1)list[countr_zero(m)]|=1u<<i;
            sort(list.begin(),list.end());
            if(best.empty()||list<best)best=list;
            return;
        }
        int b=a+1;while(b<k&&row[order[b]]==row[order[a]])++b;
        do{self(self,b);}while(next_permutation(order.begin()+a,order.begin()+b));
    };
    visit(visit,0);return best;
}
int main(int argc,char**argv){
    assert(argc==3||argc==4);ifstream in(argv[1]);assert(in);
    const int maxSize=stoi(argv[2]),sites=argc==4?stoi(argv[3]):13;
    map<Key,Family> active{{{}, {}}};
    vector<map<Key,Family>> legacy(maxSize+1);
    string l;
    while(getline(in,l)){
        istringstream s(l);int d;s>>d;if(d>maxSize)continue;
        Family a;Row x,support=0;while(s>>x){a.push_back(x);support|=x;}
        if(bit_width(support)>sites)continue;
        assert(popcount(support)==bit_width(support));assert(int(a.size())==d);
        assert(legacy[d].emplace(canonical(a),a).second);
    }
    for(int n=1;n<=maxSize;n++){
        map<Key,Family> next;unsigned long long raw=0;
        for(auto const& [old,family]:active){
            Row mask=0;for(auto e:family)mask|=e;
            int s=bit_width(mask);
            // Fresh sites can be moved to the next unused labels.
            for(int a=0;a<sites;a++)for(int b=a+1;b<sites;b++)for(int c=b+1;c<sites;c++){
                Row e=(1u<<a)|(1u<<b)|(1u<<c);Row y=e>>s;
                if(y&(y+1))continue;
                if(find(family.begin(),family.end(),e)!=family.end())continue;
                bool good=true;for(int i=0;i<n-1;i++)for(int j=0;j<i;j++)good&=!sunflower(family[i],family[j],e);
                if(!good)continue;
                ++raw;
                Family f=family;f.push_back(e);next.emplace(canonical(f),f);
            }
        }
        assert(next.size()==legacy[n].size());
        for(auto const& [key,f]:next)assert(legacy[n].contains(key));
        cout<<"size "<<n<<" candidate augmentations "<<raw<<" isomorphism types "<<next.size()<<" catalogue equality verified"<<endl;
        active=move(next);
    }
}
