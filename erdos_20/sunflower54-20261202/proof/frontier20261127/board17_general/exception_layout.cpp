// Every row intersecting the five exceptional sites of degrees 3,3,7,7,8.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;using V=vector<int>;
int main(){
    map<array<int,4>,int> ids;int d,x,y,z,nid=0;ifstream in("../../frontier20261120_push/next/tokens.txt");
    while(in>>d>>x>>y>>z){ids[{d,x,y,z}]=nid++;}
    const vector<V> degs{{3,14,14,14},{7,14,14,14},{8,14,14,14},{7,7,14,14},{7,8,14,14}};
    set<array<int,4>> layouts;map<V,int> ports;
    for(auto ds:degs)for(int hh=0;hh<16;hh++)for(int ee=0;ee<4096;ee++){
        int h[4],g[4][4]{},m=59,j=0;for(int i=0;i<4;i++){h[i]=hh>>i&1;m+=2*h[i]-ds[i];}
        for(int a=0;a<4;a++)for(int b=a+1;b<4;b++){g[a][b]=g[b][a]=(ee>>(2*j++))&3;m+=g[a][b];}
        if(m<0||m>20)continue;array<int,4> tok{};array<V,4> keys;bool ok=true;
        for(int a=0;a<4;a++){array<int,4>tag{ds[a]};int fixed=1,n=0;V marks;
            for(int b=0;b<4;b++)if(b!=a){tag[++n]=4*h[b]+g[a][b];fixed+=h[b]+g[a][b];
                if(ds[b]!=14)marks.push_back(16*ds[b]+1+popcount((unsigned)hh)-h[a]-h[b]+g[a][b]);}
            sort(tag.begin()+1,tag.end());auto t=ids.find(tag);
            if(t==ids.end()||ds[a]<fixed||ds[a]-fixed>10){ok=false;break;}
            sort(marks.begin(),marks.end());V key{ds[a],t->second};key.insert(key.end(),marks.begin(),marks.end());keys[a]=key;
        }
        if(ok){for(int a=0;a<4;a++){auto[it,add]=ports.emplace(keys[a],ports.size());tok[a]=it->second;}sort(tok.begin(),tok.end());layouts.insert(tok);}
    }
    ofstream pf("exception_ports.txt"),lf("exception_rows.txt");for(auto&[k,id]:ports){pf<<id;for(int a:k)pf<<' '<<a;pf<<'\n';}
    for(auto v:layouts){for(int q:v)lf<<q<<' ';lf<<'\n';}
    cout<<"arithmetic simultaneous rare rows "<<layouts.size()<<" ports "<<ports.size()<<endl;
}
