// Orbits of pairs of ordinary four-sets under the automorphisms of the central link.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char**argv){
    assert(argc==3);ifstream in(argv[1]);ofstream out(argv[2],ios::binary);assert(in&&out);
    array<int,16> link;for(int&r:link)in>>r;int ngen;in>>ngen;
    vector<int> rows,idx(1<<17,-1);
    for(int m=0;m<(1<<17);m++)if(popcount(unsigned(m))==4){idx[m]=rows.size();rows.push_back(m);}
    int n=rows.size();vector<vector<int>> maps;
    for(int a=0;a<ngen;a++){
        array<int,17> g;for(auto& v:g)in>>v;
        auto move=[&](unsigned m){int res=0;for(;m;m&=m-1)res|=1<<g[countr_zero(m)];return res;};
        for(int r:link)assert(find(link.begin(),link.end(),move(r))!=link.end());
        vector<int> t;for(int r:rows)t.push_back(idx[move(r)]);maps.push_back(t);
    }
    vector<int> ids(n*n,-1),queue;int next=0,illegal=0;
    for(int i=0;i<n;i++)for(int j=i;j<n;j++)if(ids[i*n+j]==-1){
        bool ok=true;int ab=rows[i]&rows[j];
        for(int t:link)if((rows[i]&t)==ab&&(rows[j]&t)==ab)ok=false;
        int value=ok?next++:-2;illegal+=!ok;
        queue.clear();queue.push_back(i*n+j);ids[i*n+j]=ids[j*n+i]=value;
        for(size_t a=0;a<queue.size();a++){int m=queue[a]/n,b=queue[a]%n;for(const auto &g:maps){
            int u=g[m],v=g[b];if(ids[n*u+v]!=-1)continue;
            ids[n*u+v]=ids[n*v+u]=value;queue.push_back(n*u+v);
        }}
    }
    out.write(reinterpret_cast<char*>(ids.data()),ids.size()*sizeof(int));
    cout<<argv[1]<<" rows "<<n<<" admissible pair orbits "<<next<<" incompatible pair orbits "<<illegal<<endl;
}
