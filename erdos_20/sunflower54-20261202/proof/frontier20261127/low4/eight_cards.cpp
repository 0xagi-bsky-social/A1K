// Canonical triple systems by permuting up to seven row labels, never point labels.
#include <algorithm>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;using V=vector<int>;
V canon(const V& rows){
    int n=rows.size();V cols;
    unsigned support=0;for(int r:rows)support|=r;
    for(unsigned q=support;q;q&=q-1){
        int p=q&-q,word=0;for(int i=0;i<n;i++)if(rows[i]&p)word|=1<<i;
        cols.push_back(word);
    }
    map<V,V> colors;
    for(int i=0;i<n;i++){
        V key,inter;for(int b:cols)if(b>>i&1)key.push_back(popcount(unsigned(b)));
        sort(key.begin(),key.end());
        for(int j=0;j<n;j++)if(i!=j)inter.push_back(popcount(unsigned(rows[i]&rows[j])));
        sort(inter.begin(),inter.end());key.insert(key.end(),inter.begin(),inter.end());
        colors[key].push_back(i);
    }
    vector<V> groups;for(auto[g,list]:colors)groups.push_back(list);
    V best,order(n);
    auto visit=[&](auto&&self,int j,int start)->void{
        if(j==int(groups.size())){
            unsigned char remap[128]={};int N=1<<n;
            for(int k=1;k<N;k++){unsigned l=k&-k;remap[k]=remap[k^l]|(1<<order[countr_zero(l)]);}
            V key;key.reserve(cols.size());for(int c:cols)key.push_back(remap[c]);
            sort(key.begin(),key.end());if(best.empty()||key<best)best=move(key);return;
        }
        const auto&from=groups[j];auto perm=from;
        do{for(int i=0;i<int(perm.size());i++)order[perm[i]]=start+i;self(self,j+1,start+perm.size());}
        while(next_permutation(perm.begin(),perm.end()));
    };
    assert(n<=7);visit(visit,0,0);return best;
}
int main(int argc,char**argv){
    assert(argc==3);ifstream src(argv[1]);ofstream out(argv[2]);string line;vector<V> seven,eight;
    while(getline(src,line)){istringstream in(line);int d,t;in>>d;V L;while(in>>t)L.push_back(t);if(d==7)seven.push_back(L);if(d==8)eight.push_back(L);}
    map<V,int> ids;for(int i=0;i<int(seven.size());++i){auto key=canon(seven[i]);assert(!ids.contains(key));ids[key]=i;}
    for(int j=0;j<int(eight.size());++j){
        out<<j;for(int k=0;k<8;k++){V sub=eight[j];sub.erase(sub.begin()+k);out<<" "<<ids.at(canon(sub));}out<<"\n";
    }
    cout<<"canonical seven-links "<<ids.size()<<" distinct eight-links "<<eight.size()<<" checked deletions "<<8*eight.size()<<endl;
}
