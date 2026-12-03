// Twenty disjoint partners on at most fourteen sites. The p-star fixes the
// p-slice of every other site's complete star inside that neighborhood.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <vector>
using namespace std;
using Vec=vector<int>;using Prices=array<int,11>;
constexpr int p=1<<17;
bool sf(int a,int b,int c){return (c&(a|b))==(a&b);}
int weight(const Vec& rows){
    int w=3*int(rows.size()*rows.size());
    for(int i=0;i<int(rows.size());i++)for(int j=0;j<i;j++)w+=6*!(rows[i]&rows[j])-2*(popcount(unsigned(rows[i]&rows[j]))==2);
    return w;
}
Vec signature(const Vec& rows,int bit){
    Vec edges;for(int r:rows)if(r&bit)edges.push_back(r^bit);Vec code;
    while(!edges.empty()){
        int seen=edges.back(),n=1;edges.pop_back();
        for(;;){auto a=find_if(edges.begin(),edges.end(),[&](int e){return bool(e&seen);});
            if(a==edges.end())break;seen|=*a;n++;edges.erase(a);}
        code.push_back(16*n+popcount(unsigned(seen)));
    }
    sort(code.begin(),code.end());return code;
}
using Frontier=array<array<array<int,3>,2>,81>;
void blank(Frontier& f){for(auto& t:f)for(auto& a:t)a.fill(-10000);}
struct Project{
    map<Vec,Prices> bounds;vector<Vec> roots;long long dfs=0;int budget=0;
    void load(const char* fn){
        ifstream f(fn);assert(f);string line;while(getline(f,line)){
            istringstream z(line);int d,t,span=0;z>>d;Vec rows;while(z>>t){rows.push_back(t);span|=t;}assert(rows.size()==size_t(d));
            if(d==16)roots.push_back(rows);if(d>10||bit_width(unsigned(span))>13)continue;
            int w=weight(rows);for(int i=0;i<13;i++){Vec sig=signature(rows,1<<i);auto it=bounds.find(sig);
                if(it==bounds.end()){Prices a;a.fill(-10000);it=bounds.emplace(sig,a).first;}
                it->second[d]=max(it->second[d],w);if(sig.empty())it->second[0]=0;
            }
        }assert(roots.size()==37);
    }
    bool extension(const Vec& K,const Vec& outside,Vec& selected,int need){
        if(!need)return true;if(int(outside.size())<need)return false;if(--budget<0)return true;++dfs;
        // An independent color of this compatibility graph contains at most
        // one actual choice. Fixed p-rows repel pairs with all intersection cores.
        vector<Vec> colors;
        auto edge=[&](int a,int b){
            for(int r:K)if(sf(r|p,a,b))return false;
            for(int r:selected)if(sf(r,a,b))return false;
            return true;
        };
        for(int z:outside){
            auto i=colors.begin();while(i!=colors.end()&&any_of(i->begin(),i->end(),[&](int w){return edge(w,z);}))++i;
            if(i==colors.end())colors.push_back({z});else i->push_back(z);
        }
        Vec order,levels;for(int j=0;j<int(colors.size());j++)for(int z:colors[j]){order.push_back(z);levels.push_back(j+1);}
        for(int j=int(order.size())-1;j>=0&&levels[j]>=need;j--){
            int h=order[j];Vec next;for(int l=0;l<j;l++)if(edge(h,order[l]))next.push_back(order[l]);
            selected.push_back(h);bool yes=extension(K,next,selected,need-1);selected.pop_back();if(yes)return true;
        }
        return false;
    }
    bool test(const Vec& K,int S,const Vec& full,const Prices*,int& result,int kmin){
        Vec H;int k=0;for(int r:K)if(!(S&r)){H.push_back(r);k++;}
        if(k>=11){result=-1;return false;}if(k<kmin)return true;
        int wp=weight(H);Vec outside;
        for(int t:full)if(!(t&S)&&all_of(H.begin(),H.end(),[&](int r){return bool(t&r);}))outside.push_back(t);
        Frontier best,next;blank(best);best[k][k==10][k>=9]=wp;
        for(int v=0;v<17;v++)if(!(S&(1<<v))){
            int mask=1<<v,h=0;for(int t:H)h+=bool(t&mask);
            auto it=bounds.find(signature(H,mask));if(it==bounds.end()){result=-1;return false;}
            Vec ext;for(int t:outside)if(t&mask)ext.push_back(t);int hi=min(10,h+int(ext.size())),lo=h;
            Vec fixed;for(int t:H)if(t&mask)fixed.push_back(p|t);
            for(;hi>h;--hi){budget=35;if(extension(K,ext,fixed,hi-h))break;}
            blank(next);for(int n=0;n<=80;n++)for(int ten=0;ten<2;ten++)for(int high=0;high<3;high++)if(best[n][ten][high]>=0){
                for(int d=lo;d<=hi&&n+d<=80;d++)if(it->second[d]>=0){
                    auto& y=next[n+d][ten||(d==10)][min(2,high+(d>=9))];
                    y=max(y,best[n][ten][high]+it->second[d]);
                }
            }best.swap(next);
        }
        result=best[80][1][2];return result>=2520;
    }
};
int main(int argc,char**argv){
    assert(argc>=5);Project proj;proj.load(argv[1]);string dir=argv[2];int kmin=stoi(argv[3]);
    Vec all;for(int t=0;t<p;t++)if(popcount(unsigned(t))==4)all.push_back(t);
    for(int j=4;j<argc;j++){
        int i=stoi(argv[j]);const Vec& K=proj.roots.at(i);
        ifstream f(dir+"/mate_bound_"+to_string(i)+".txt"),g(dir+"/group_"+to_string(i)+".txt");assert(f&&g);
        for(int z:K){int r;g>>r;assert(z==r);}
        int ng;g>>ng;vector<array<int,17>> perms(ng);for(auto& pp:perms)for(int& v:pp)g>>v;
        vector<int> orbit(p);for(int t:all)if(!orbit[t]){Vec queue{t};orbit[t]=t;for(int n=0;n<int(queue.size());n++)for(auto& perm:perms){
            int r=0;for(int u=queue[n];u;u&=u-1)r|=1<<perm[countr_zero(unsigned(u))];
            if(!orbit[r]){orbit[r]=t;queue.push_back(r);}assert(orbit[r]==t);
        }}
        int t,k,u;map<int,int> seen;array<int,17> exclusions{},tests{};ofstream out(dir+"/local_twenty_"+to_string(i)+".txt");
        while(f>>t>>k>>u){
            if(u<20||k<kmin)continue;auto it=seen.find(orbit[t]);int z=10000;
            if(it==seen.end()){proj.test(K,orbit[t],all,nullptr,z,kmin);it=seen.emplace(orbit[t],z).first;}
            z=it->second;++tests[k];if(z<2520)++exclusions[k];out<<t<<' '<<k<<' '<<z<<'\n';
        }
        cout<<i<<" orbit tests "<<seen.size()<<" DFS "<<proj.dfs<<" exclusions";
        for(int j=kmin;j<=16;j++)if(tests[j])cout<<' '<<j<<'='<<exclusions[j]<<'/'<<tests[j];cout<<endl;
    }
}
