// Labelled four-set extension in reverse lexicographic order; independent of the star generator.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using F=vector<unsigned>;
int N,M,V;unsigned long long visits,cutoff;bool unfinished;
bool usable(const F& rows,unsigned t){
    F intersections;
    for(unsigned r:rows){
        auto u=r&t;if(popcount(u)>2)return false;
        for(unsigned j=0;j<intersections.size();j++)if(u==intersections[j]&&u==(rows[j]&r))return false;
        intersections.push_back(u);
    }return true;
}
bool approx(const F& rows){
    vector<int> cap(V,8);
    for(int p=0;p<V;++p){
        F g;for(unsigned r:rows)if(r&(1u<<p))g.push_back(r^(1u<<p));
        for(unsigned r:g){F near;for(unsigned s:g)if(s!=r&&(r&s))near.push_back(s);
            for(unsigned a:near)for(unsigned b:near)if(!(a&b))cap[p]=6;
        }
        if(g.size()>static_cast<unsigned>(cap[p]))return false;
    }
    for(unsigned r:rows){
        int d=0,b=0;
        for(unsigned t:rows)d+=!(t&r);
        if(d>M)return false;
        for(int p=0;p<V;p++)if(r&(1u<<p)){
            unsigned paired=0;
            for(unsigned t:rows)if(t!=r&&(t&(1u<<p)))paired|=(t&r)^(1u<<p);
            b+=cap[p]+min(4,cap[p]-1-popcount(paired));
        }
        if(b<2*(N-M)+2)return false;
    }
    return true;
}
bool pairOk(unsigned x,unsigned y,const F&f){auto meet=x&y;if(popcount(meet)>2)return false;return none_of(f.begin(),f.end(),[&](unsigned z){return (x&z)==meet&&(y&z)==meet;});}
bool dfs(F& rows,const F& pool){
    if(static_cast<int>(rows.size())==N)return true;
    if(++visits>cutoff){unfinished=true;return false;}
    if(rows.size()+pool.size()<static_cast<unsigned>(N)||!approx(rows))return false;
    int need=N-rows.size();
    F remain=pool;int colors=0;
    while(!remain.empty()&&colors<need){
        F independent,rem;
        for(auto a:remain){
            if(none_of(independent.begin(),independent.end(),[&](auto b){return pairOk(a,b,rows);}))independent.push_back(a);
            else rem.push_back(a);
        }
        remain=std::move(rem);colors++;
    }
    if(colors<need)return false;
    for(unsigned i=0;i+need<=pool.size();i++){
        unsigned a=pool[i];F more;
        for(unsigned j=i+1;j<pool.size();j++)if(pairOk(a,pool[j],rows))more.push_back(pool[j]);
        rows.push_back(a);if(dfs(rows,more))return true;rows.pop_back();
        if(unfinished)return false;
    }
    return false;
}
int main(int argc,char**argv){
    N=stoi(argv[1]);M=stoi(argv[2]);V=stoi(argv[3]);cutoff=stoull(argv[4]);
    ifstream base("star8.txt"),boards(argv[5]);F star;unsigned a;while(base>>a)star.push_back(a);
    string line;unsigned num=0,open=0,found=0;unsigned long long total=0;
    while(getline(boards,line)){
        istringstream row(line);unsigned ix,count;unsigned long long old;string result;if(!(row>>ix>>count>>old>>result))return 1;
        F h=star;while(row>>a){if(find(h.begin(),h.end(),a)!=h.end())continue;if(!usable(h,a))return 2;h.push_back(a);}
        F pool;
        for(unsigned i=1u<<V;i--;){if(popcount(i)==4&&usable(h,i)){bool sat=false;
            for(int j=0;j<V;j++)if((i>>j&1)&&count_if(h.begin(),h.end(),[&](auto t){return t>>j&1;})==8)sat=true;
            if(!sat)pool.push_back(i);}}
        visits=0;unfinished=false;bool yes=dfs(h,pool);total+=visits;num++;if(yes)found++;if(unfinished)open++;
        if(yes||unfinished){cout<<ix<<" "<<(yes?"witness":"open")<<" "<<visits;for(auto r:h)cout<<" "<<r;cout<<"\n";cout.flush();}
        if(num%100==0)cerr<<"checked "<<num<<" open "<<open<<" found "<<found<<"\n";
    }
    cerr<<"total "<<num<<" open "<<open<<" found "<<found<<" calls "<<total<<"\n";
}
