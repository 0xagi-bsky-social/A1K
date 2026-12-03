// Complete stars with one mark for the unique sixteen-point; row tokens
// remember its appearance and the local incident tag at that marked point.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;using V=vector<int>;
int token(int d,array<int,3> a){sort(a.begin(),a.end());return 9*(((d*8+a[0])*8+a[1])*8+a[2]);}
int sig(const V& K,int j){
    V es,co;for(int t:K)if(t>>j&1)es.push_back(t^(1<<j));
    while(!es.empty()){int m=es.back(),e=1;es.pop_back();
        for(;;){auto q=find_if(es.begin(),es.end(),[&](int z){return bool(z&m);});if(q==es.end())break;m|=*q;e++;es.erase(q);}
        co.push_back(8*popcount(unsigned(m))+e);}
    sort(co.begin(),co.end());int v=0;for(int t:co)v=v*64+t;return v;
}
int main(int argc,char**argv){
    assert(argc==5);ifstream links(argv[1]),cells(argv[2],ios::binary),domains(argv[3]);string dir=argv[4];assert(links&&cells&&domains);
    map<V,int> masks;int d,mask;while(domains>>d>>mask){V K(d);for(int&r:K)domains>>r;masks[K]=mask;}
    set<int> seven;ifstream allowed(dir+"/seven_all_known.txt");assert(allowed);int z;while(allowed>>z)seven.insert(z);
    set<V> stars,rows;int count[21]{};string line;ofstream roots(dir+"/token_roots.txt");
    while(getline(links,line)){
        istringstream in(line);in>>d;int id=count[d]++;if(d<7||d>16||d==7&&!seven.count(id))continue;V K(d);int used=0;for(int&t:K){in>>t;used|=t;}
        int span=bit_width(unsigned(used));if(span>17)continue;V sorted=K;sort(sorted.begin(),sorted.end());
        int available=d==16?0:masks.at(sorted);if(d<16&&!available)continue;
        V atoms;vector<array<int,17>> marked(d);int w=0;
        for(int n=0;n<d;n++){
            int t=K[n];array<int,3>a{};int k=0;for(int bits=t;bits;bits&=bits-1){int b=bits&-bits,c=0;
                for(int r:K)if(t!=r){int u=t&r;c+=(u==b)+4*(u==(t^b));}a[k++]=c;marked[n][countr_zero(unsigned(b))]=1+c;}
            w+=3*d;for(int r:K)w+=3*!(r&t)-(popcount(unsigned(r&t))==2);atoms.push_back(token(d,a));
        }
        if(d==16){roots<<id<<' '<<w;for(int v=0;v<17;v++)roots<<' '<<sig(K,v);for(int t:atoms)roots<<' '<<t;roots<<'\n';continue;}
        for(int v=0;v<=min(16,span);v++)if(available>>v&1){
            V o{sig(K,v),d,w};for(int n=0;n<d;n++)o.push_back(atoms[n]+marked[n][v]);sort(o.begin()+3,o.end());stars.insert(o);
        }
    }
    array<unsigned char,16> c;while(cells.read((char*)c.data(),16)){if(c[0]>19)continue;array<int,4>d{};
        for(int i=0;i<4;i++)for(int m=0;m<16;m++)if(m>>i&1)d[i]+=c[m];
        if(*min_element(d.begin(),d.end())<7||count_if(d.begin(),d.end(),[](int d){return d==16;})>1)continue;
        V row{19-c[0]};bool good=true;for(int i=0;i<4;i++){array<int,3>a{};int n=0,extra=0,charge=2*c[0];
            for(int j=0;j<4;j++)if(j!=i){int b=(1<<i)|(1<<j),co=0;for(int m=0;m<16;m++)if((m&b)==b)co+=c[m];
                if(d[i]+d[j]<max(19,16+co))good=false;charge+=c[1<<j];int t=c[b]+4*c[15^(1<<j)];a[n++]=t;if(d[j]==16)extra=t+1;}
            if(charge>59)good=false;row.push_back(token(d[i],a)+extra);}
        if(good){sort(row.begin()+1,row.end());rows.insert(row);}
    }
    ofstream fs(dir+"/rooted_star_tokens.txt"),fr(dir+"/rooted_row_tokens.txt");
    for(auto& s:stars){for(int z:s)fs<<z<<' ';fs<<'\n';}for(auto& r:rows){for(int z:r)fr<<z<<' ';fr<<'\n';}
    cout<<stars.size()<<" distinct marked satellite stars "<<rows.size()<<" row options"<<endl;
}
