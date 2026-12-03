#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using Mask=uint32_t;
using std::vector;
using Key=std::basic_string<uint32_t>;

vector<int> labels(const vector<vector<int>>& signatures){
    auto keys=signatures;
    std::sort(keys.begin(),keys.end());
    keys.erase(std::unique(keys.begin(),keys.end()),keys.end());
    vector<int> colors;
    for(auto &s:signatures) colors.push_back(std::lower_bound(keys.begin(),keys.end(),s)-keys.begin());
    return colors;
}
Key canon(const vector<Mask>& f,int points){
    int k=f.size(),n=k+points;
    vector<vector<int>> adj(n);
    for(int i=0;i<k;i++) for(int j=0;j<points;j++) if(f[i]>>j&1u){
        adj[i].push_back(k+j);adj[k+j].push_back(i);
    }
    Key best;
    auto search=[&](auto&& self, vector<int> colors)->void{
        for(;;){
            vector<vector<int>> sig(n);
            for(int i=0;i<n;i++){
                auto& z=sig[i];z.push_back(colors[i]);for(int j:adj[i])z.push_back(colors[j]);
                std::sort(z.begin()+1,z.end());
            }
            auto refined=labels(sig);
            if(refined==colors)break;
            colors=std::move(refined);
        }
        std::map<int,vector<int>> buckets;
        for(int i=0;i<k;i++)buckets[colors[i]].push_back(i);
        vector<int> bestclass;
        for(auto& [_,b]:buckets)
            if(b.size()>1 && (bestclass.empty()||b.size()<bestclass.size()))bestclass=b;
        if(bestclass.empty()){
            Key result(points,0);int d=0;
            for(auto& [_,b]:buckets){
                for(int q:adj[b[0]])result[q-k]|=1u<<d;
                ++d;
            }
            std::sort(result.begin(),result.end());if(best.empty()||result<best)best=result;
            return;
        }
        int next=*std::max_element(colors.begin(),colors.end())+1;
        for(int i:bestclass){auto copy=colors;copy[i]=next;self(self,std::move(copy));}
    };
    vector<int> colors(n,1);std::fill(colors.begin(),colors.begin()+k,0);
    search(search,std::move(colors));return best;
}

bool clique(Mask candidates,int need,const vector<Mask>& neighbors){
    if(need==0)return true;
    while(std::popcount(candidates)>=need){
        int i=std::countr_zero(candidates);candidates&=candidates-1;
        if(clique(candidates&neighbors[i],need-1,neighbors))return true;
    }
    return false;
}
vector<Mask> decode(const Key& cols,int k){
    vector<Mask> f(k);
    for(size_t j=0;j<cols.size();j++)for(int i=0;i<k;i++)
        if(cols[j]>>i&1u)f[i]|=(1u<<j);
    return f;
}
int main(int argc,char** argv){
    if(argc!=4&&argc!=5)return 2;
    bool limit_intersecting=argc==4;
    if(argc==5&&std::string(argv[4])!="--allow-intersecting-nine")return 2;
    const int start=std::stoi(argv[2]),end=std::stoi(argv[3]);
    if(start<3||start>end||end>(limit_intersecting?16:20))return 2;
    std::ifstream input(argv[1]);if(!input)return 1;
    vector<vector<Mask>> level;std::string line;
    while(std::getline(input,line)){
        std::istringstream in(line); vector<Mask> f; Mask x=0;
        while(in>>x)f.push_back(x);
        if(int(f.size())!=start)return 3;
        level.push_back(std::move(f));
    }
    for(int k=start+1;k<=end;k++){
        long long attempted=0; std::set<Key> next;
        for(const auto& f:level){
            Mask support=0;for(Mask r:f)support|=r;
            int p=std::bit_width(support);
            if(p>18)continue;
            vector<Mask> neighbors(k-1);
            for(int i=0;i<k-1;i++)for(int j=0;j<k-1;j++)if(i!=j&&(f[i]&f[j]))neighbors[i]|=1u<<j;
            if(limit_intersecting&&clique((1u<<(k-1))-1,9,neighbors))continue;
            for(int a=0;a<=p;a++)for(int b=a+1;b<=p+1;b++)for(int c=b+1;c<=p+2&&c<18;c++){
                if((a>=p)+(b>=p)+(c>=p)!=std::max(0,c+1-p))continue;
                Mask r=(1u<<a)|(1u<<b)|(1u<<c);
                if(std::find(f.begin(),f.end(),r)!=f.end())continue;
                bool ok=true;Mask hits=0;
                for(int i=0;i<k-1&&ok;i++){
                    if(r&f[i])hits|=1u<<i;
                    for(int j=0;j<i;j++)if((f[i]&r)==(f[j]&r)&&(f[j]&r)==(f[i]&f[j])){ok=false;break;}
                }
                if(!ok||(limit_intersecting&&clique(hits,8,neighbors)))continue;
                auto g=f;g.push_back(r);++attempted;
                next.insert(canon(g,std::max(p,c+1)));
            }
        }
        level.clear();
        std::ofstream out("eligible_"+std::to_string(k)+".txt");if(!out)return 4;
        for(const auto& s:next){auto f=decode(s,k);for(auto r:f)out<<r<<' ';out<<'\n';level.push_back(std::move(f));}
        std::cout<<k<<" presentations "<<attempted<<" classes "<<level.size()<<std::endl;
    }
}
