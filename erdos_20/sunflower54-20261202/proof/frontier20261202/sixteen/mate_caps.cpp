// Bound the disjoint mates of each row outside a fixed degree-sixteen star.
// A surviving mate T must hit every p-row disjoint from S. Distinct T,U
// must intersect and cannot make a sunflower with a fixed p-row.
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
using Vec=vector<int>;
bool sunflower(int x,int y,int z){return (x&y)==(x&z)&&(x&y)==(y&z);}
struct Run {
    vector<Vec> ok;Vec rows;int budget=0;
    // Returns true on a timeout, preserving the upper bound.
    bool search(const Vec& pool,Vec& fixed,int goal){
        if(!goal)return true;if(int(pool.size())<goal)return false;
        if(--budget<0)return true;
        vector<Vec> colors;Vec order,sizes;
        for(int x:pool){
            size_t k=0;for(;k<colors.size();++k){
                bool fits=true;for(int y:colors[k])if(ok[x][y]){fits=false;break;}
                if(fits)break;
            }
            if(k==colors.size())colors.emplace_back();colors[k].push_back(x);
        }
        if(int(colors.size())<goal)return false;
        for(size_t k=0;k<colors.size();++k)for(int x:colors[k]){order.push_back(x);sizes.push_back(k+1);}
        for(int j=int(order.size())-1;j>=0;j--){
            if(sizes[j]<goal)return false;int x=order[j];Vec left;
            for(int i=0;i<j;i++)if(ok[x][order[i]]){
                bool safe=true;for(int a:fixed)if(sunflower(rows[a],rows[x],rows[order[i]])){safe=false;break;}
                if(safe)left.push_back(order[i]);
            }
            fixed.push_back(x);bool r=search(left,fixed,goal-1);fixed.pop_back();if(r)return true;
        }
        return false;
    }
};
int main(int argc,char**argv){
    assert(argc>=4);ifstream in(argv[1]);assert(in);vector<Vec> roots;string l;while(getline(in,l)){
        istringstream s(l);int d;s>>d;if(d!=16)continue;Vec f(d);for(auto& r:f)s>>r;roots.push_back(f);}
    assert(roots.size()==37);Vec all;for(int b=0;b<(1<<17);b++)if(popcount(unsigned(b))==4)all.push_back(b);
    for(int arg=3;arg<argc;arg++){
        int i=stoi(argv[arg]);const auto&K=roots.at(i);int used=0;for(int r:K)used|=r;
        int span=bit_width(unsigned(used));assert(used==(1<<span)-1);vector<int> mark(1<<17);
        for(int s:all)for(int j=0;j<16;j++)if(!(K[j]&s))mark[s]|=1<<j;
        map<int,int> cache;ofstream out(string(argv[2])+to_string(i)+".txt");assert(out);
        array<int,21> dist{};int tight=0;
        for(int s:all){
            int z=s&used,lo=popcount(unsigned(s^z));z|=((1<<lo)-1)<<span;int k=popcount(unsigned(mark[s]));auto it=cache.find(z);
            if(it==cache.end()){
                int cap=(k>=12?18:20);
                if(k>=6){
                    Run h;for(int t:all)if(!(z&t)&&!(mark[z]&mark[t]))h.rows.push_back(t);
                    int n=h.rows.size();cap=min(cap,k+n);Vec deg(n),pool(n),fixed;iota(pool.begin(),pool.end(),0);
                    h.ok.assign(n,Vec(n));for(int j=0;j<n;j++)for(int a=0;a<j;a++)if(h.rows[j]&h.rows[a]){
                        bool valid=true;for(int e:K)if(sunflower(h.rows[j],h.rows[a],e)){valid=false;break;}
                        if(valid){h.ok[a][j]=h.ok[j][a]=1;deg[a]++;deg[j]++;}
                    }
                    sort(pool.begin(),pool.end(),[&](int a,int b){return deg[a]>deg[b];});
                    for(;cap>k;--cap){h.budget=500;if(h.search(pool,fixed,cap-k))break;}
                }
                it=cache.emplace(z,cap).first;
            }
            int cap=it->second;assert(cap>=k&&cap<=20);
            out<<s<<' '<<k<<' '<<cap<<'\n';++dist[cap];tight+=cap<(k>=12?18:20);
        }
        cout<<i<<" improved rows "<<tight<<" / "<<all.size()<<" distribution";
        for(int g=0;g<=20;g++)if(dist[g])cout<<' '<<g<<'='<<dist[g];cout<<endl;
    }
}
