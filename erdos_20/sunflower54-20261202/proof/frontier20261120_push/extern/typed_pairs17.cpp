// Reconstruct every labelled pair fibre e_ij compatible with an unordered four-corner signature.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
int main(int argc,char**argv){if(argc!=4)return 2;ifstream tok(argv[1]),rows(argv[2],ios::binary);ofstream out(argv[3],ios::binary);vector<array<int,4>>ts;array<int,4>u{};while(tok>>u[0]>>u[1]>>u[2]>>u[3])ts.push_back(u);
 array<uint16_t,4>R;uint32_t ix=0;long long states=0;while(rows.read((char*)R.data(),8)){
    array<array<int,3>,4> words;array<int,4> sums{},h{};int total=0,pairs=0,sd=0,hi=0;
    for(int i=0;i<4;i++){auto T=ts[R[i]];sd+=T[0];hi+=T[0]==16;for(int a=0;a<3;a++){int w=T[a+1];sums[i]+=w/4;total+=w/4;pairs+=w%4;words[i][a]=w;}}
    if(total%3||pairs%2)return 3;total/=3;pairs/=2;int g=60+2*total+pairs-sd;
    if(g<=18&&g>=13&&hi<=1&&1+total+pairs<=13){
       for(int i=0;i<4;i++)h[i]=total-sums[i];int e[4][4]={};set<array<uint8_t,6>> all;
       auto loop=[&](auto&& self,int i)->void{
          if(i==4){array<uint8_t,6> v{};int at=0;for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)v[at++]=1+e[a][b]+total-h[a]-h[b];all.insert(v);return;}
          auto w=words[i];sort(w.begin(),w.end());do{bool ok=true;int at=0;for(int j=0;j<4;j++)if(i!=j){int z=w[at++];if(z/4!=h[j]||(j<i&&e[j][i]!=z%4))ok=false;e[i][j]=z%4;}
          if(ok)self(self,i+1);}while(next_permutation(w.begin(),w.end()));
       };loop(loop,0);if(all.empty())return 4;
       for(auto&v:all){out.write((const char*)&ix,4);out.write((const char*)v.data(),6);states++;}
    }ix++;
 }
 cout<<"input row tuples "<<ix<<" typed max18 rows "<<states<<endl;
}
