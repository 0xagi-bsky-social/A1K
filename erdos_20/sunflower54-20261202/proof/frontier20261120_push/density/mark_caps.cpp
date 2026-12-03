#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using std::vector;
using I=int64_t;
const I NEG=-(I(1)<<60);
using Ray=std::array<I,29>;
struct Label{int mask,q,charge,allow[2];};
struct Shape{int W;vector<Label> labels;};
struct Inven{int s,c[4],high;};
int main(int argc,char**argv){
    const std::string rays=argc>1?argv[1]:"candidate_rays.txt";
    std::ifstream fs("marked_sites.txt"),fw(rays),fi("inventories.txt");
    if(!fs||!fw||!fi)return 1;
    vector<Ray> weights;Ray w;
    while(fw>>w[0]){for(int i=1;i<29;i++)fw>>w[i];weights.push_back(w);}
    std::map<int,vector<Shape>> all;int g,v,n;
    while(fs>>g>>v>>n){Shape f{v,vector<Label>(n)};
      for(auto& a:f.labels) fs>>a.mask>>a.q>>a.charge>>a.allow[0]>>a.allow[1];
      all[g].push_back(f);}
    vector<Inven> inventory;Inven t;
    while(fi>>t.s>>t.c[0]>>t.c[1]>>t.c[2]>>t.c[3]>>t.high)inventory.push_back(t);
    std::cout<<"# inventories "<<inventory.size()<<" rays "<<weights.size()<<"\n";
    for(int s=0;s<2;s++)for(auto &[group,shapes]:all){
      vector<int> keys;std::map<int,int> idx;vector<vector<I>> caps;
      for(const auto&f:shapes){
        int d=group==17?16:group;
        const int N=f.labels.size(), nr=weights.size();
        std::array<int,4> nums{};vector<I> value(nr);
        for(int h=0;h<nr;h++)value[h]=weights[h][28]*f.W;
        vector<std::array<vector<I>,4>> gains(N);
        for(int i=0;i<N;i++)for(int m=0;m<4;m++)if((f.labels[i].allow[s]>>m)&1){
          auto &a=f.labels[i];
          for(const auto&w:weights)gains[i][m].push_back(w[6*m+a.q-1]-w[24+m]*a.charge);}
        auto rec=[&](auto&& self,int i,int used,int marks)->void{
          if(i==N){
            int key=N-marks;
            for(int m=0;m<4;m++)key=key*10+nums[m];
            auto [j,fresh]=idx.emplace(key,idx.size());
            if(fresh){caps.push_back(vector<I>(nr,NEG));keys.push_back(key);}
            auto & cap=caps[j->second];for(int h=0;h<nr;h++)cap[h]=std::max(cap[h],value[h]);
            return;
          }
          self(self,i+1,used,marks);
          auto &a=f.labels[i];
          if(a.mask&used)return;
          for(int m=0;m<4;m++)if((a.allow[s]>>m&1)&&nums[m]<7&&marks<7){
            nums[m]++;for(int h=0;h<nr;h++)value[h]+=gains[i][m][h];
            self(self,i+1,used|a.mask,marks+1);
            for(int h=0;h<nr;h++)value[h]-=gains[i][m][h];nums[m]--;}
        };
        rec(rec,0,0,0);
      }
      for(auto &a:inventory)if(a.s==s){
        if(a.c[0]+a.c[1]+a.c[2]+a.c[3]>7)return 2;
        vector<I> cap(weights.size(),NEG);
        for(size_t i=0;i<keys.size();i++){
          int k=keys[i];bool ok=true;
          for(int j=3;j>=0;j--){if(k%10>a.c[j])ok=false;k/=10;}
          if(!ok||k>a.high-1)continue;
          for(size_t h=0;h<cap.size();h++)cap[h]=std::max(cap[h],caps[i][h]);
        }
        std::cout<<group<<" "<<s;for(auto z:a.c)std::cout<<" "<<z;std::cout<<" "<<a.high;
        for(auto z:cap)std::cout<<" "<<z;std::cout<<"\n";
      }
      std::cerr<<group<<" "<<s<<" profiles "<<keys.size()<<"\n";
    }
}
