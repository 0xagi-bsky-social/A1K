// Local contributions when the h maximum-degree points never occur together.
#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using K=vector<int>;
int signature(K const& root,int j){vector<int> es;for(int r:root)if(r>>j&1)es.push_back(r^(1<<j));
    vector<int> pieces;
    while(!es.empty()){int used=es.back(),num=0;bool again=true;while(again){again=false;for(int k=int(es.size())-1;k>=0;k--)if(es[k]&used){
        used|=es[k];++num;again=true;es.erase(es.begin()+k);}}pieces.push_back(8*popcount(unsigned(used))+num);}
    sort(pieces.begin(),pieces.end());int c=0;for(int d:pieces)c=64*c+d;return c;}
int main(int argc,char**argv){assert(argc==5);int v=stoi(argv[1]),h=stoi(argv[2]);ifstream file(argv[3]);ofstream out(argv[4]);assert(file&&out);
    map<vector<int>,int> rows;int total=0;
    for(string line;getline(file,line);){istringstream in(line);int d;in>>d;if(d<8||d>15)continue;K k(d);int support=0;for(int& r:k){in>>r;support|=r;}
        int span=bit_width(unsigned(support));if(span>v-1||d==15&&span>v-h)continue;
        array<int,17> codes{},incident{},B{};int w=0,pairs=0;
        for(int u=0;u<v-1;u++)codes[u]=signature(k,u);
        for(int i=0;i<d;i++){int b=0,z=0;for(int r:k){int m=popcount(unsigned(k[i]&r));b+=m==2;z+=m==0;}
            int charge=3*(d+z)-b;w+=charge;pairs+=b;for(int r=k[i];r;r&=r-1){int j=countr_zero(unsigned(r));B[j]+=charge;incident[j]|=1<<i;}}
        assert(!(pairs%2));pairs/=2;
        auto save=[&](int pressure,vector<int> graph){
            sort(graph.begin(),graph.end());vector<int> key{d,pressure,pairs};key.insert(key.end(),graph.begin(),graph.end());rows[key]=max(rows[key],w);
        };
        if(d==15){save(w,vector<int>(codes.begin(),codes.begin()+v-h));continue;}
        auto choose=[&](auto&& self,int left,int start,int used,int pressure,vector<int>& tags)->void{
            if(!left){save(pressure,tags);return;}bool empty=false;
            for(int j=start;j+left<=v-1;j++)if(!(used&incident[j])){if(!incident[j]&&empty)continue;if(!incident[j])empty=true;
                tags.push_back(codes[j]);self(self,left-1,j+1,used|incident[j],pressure+B[j],tags);tags.pop_back();}
        };vector<int> tags;choose(choose,h,0,0,0,tags);
    }
    for(auto& [key,weight]:rows){out<<weight;for(int j:key)out<<' '<<j;out<<'\n';}
    cout<<"sites "<<v<<" isolated maxima "<<h<<" physical score signatures "<<rows.size()<<endl;
}
