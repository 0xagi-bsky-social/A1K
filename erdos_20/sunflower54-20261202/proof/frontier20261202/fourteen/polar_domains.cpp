// Prove lower bounds for the maximum degree on selected vertices of a rooted fourteen-link.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using Triple=array<int,3>;
struct Table { array<array<unsigned char,64>,64> possible{}; };
struct Face {Triple site,table;};
int code(Triple a){return (a[0]*8+a[1])*8+a[2];}
int graph(const vector<int>& K,int y){
 vector<int> a,c;for(int r:K)if(r>>y&1)a.push_back(r^(1<<y));
 while(!a.empty()){int m=a.back(),l=1;a.pop_back();
   auto find=[&](){return find_if(a.begin(),a.end(),[&](int e){return bool(e&m);});};
   for(auto i=find();i!=a.end();i=find()){m|=*i;l++;a.erase(i);}
   c.push_back(8*popcount(unsigned(m))+l);}
 sort(c.begin(),c.end());int id=0;for(int z:c)id=64*id+z;return id;
}
int main(int argc,char**argv){
    assert(argc==6);int v=stoi(argv[1]);ifstream input(argv[2],ios::binary),links(argv[3]);ofstream out(argv[4]);assert(input&&links&&out);
    array<uint8_t,16> c;map<int,set<Triple>> records;array<Table,512> bank{};
    while(input.read(reinterpret_cast<char*>(c.data()),16)){
        array<int,4>d{};for(int i=0;i<4;++i)for(int m=0;m<16;m++)if(m>>i&1)d[i]+=c[m];
        bool ok=true;for(int i=0;i<4;++i)for(int j=0;j<i;++j){
            int mask=(1<<i)|(1<<j),co=0;for(int m=0;m<16;m++)if((m&mask)==mask)co+=c[m];
            if(d[i]+d[j]<max(19,16+co))ok=false;
        }
        if(!ok)continue;
        array<int,4> a{0,1,2,3};
        do{if(d[a[3]]!=14)continue;Triple t,h;for(int i=0;i<3;i++){
            t[i]=c[(1<<a[3])|(1<<a[i])]+4*c[15^(1<<a[i])];h[i]=d[a[i]]-9;assert(0<=h[i]&&h[i]<6);}
            records[code(t)].insert(h);
        }while(next_permutation(a.begin(),a.end()));
    }
    for(auto& [id,grades]:records){
        auto &m=bank[id].possible;
        for(auto h:grades)m[1<<h[0]][1<<h[1]]|=1<<h[2];
        for(int a=1;a<64;a++)for(int b=1;b<64;b++){
            if(a&(a-1))m[a][b]=m[a&(a-1)][b]|m[a&-a][b];
            else if(b&(b-1))m[a][b]=m[a][b&(b-1)]|m[a][b&-b];
        }
    }
    map<int,vector<array<int,3>>> pay;int gi,di,wi,bi;ifstream wf(argv[5]);assert(wf);
    while(wf>>gi>>di>>wi>>bi)pay[gi].push_back({di,wi,bi});
    const int maxW[6]={359,442,533,636,741,858};int index=0;
    for(string line;getline(links,line);){
        istringstream in(line);int d;in>>d;if(d!=14)continue;
        vector<int>K(d);int support=0;for(auto& x:K){in>>x;support|=x;}
        int root=index++; if(bit_width(unsigned(support))>=v)continue;
        int weight=3*d*d;for(int x:K)for(int y:K)weight+=3*int((x&y)==0)-int(popcount(unsigned(x&y))==2);
        array<int,17> multiplicity{};vector<Face> faces;
        for(int edge:K){
            Triple coord,t,idx;int n=0;
            for(int m=edge;m;m&=m-1){
                int b=m&-m;int s=0;for(int r:K)if(r!=edge)s+=int((r&edge)==b)+4*int((r&edge)==(edge^b));
                coord[n]=countr_zero(unsigned(b));++multiplicity[coord[n]];t[n++]=s;
            }
            for(int j=0;j<3;++j)idx[j]=code({t[(j+1)%3],t[(j+2)%3],t[j]});
            faces.push_back({coord,idx});
        }

        constexpr int rates=5;
        constexpr int ra[rates]={1,0,1,1,4},rb[rates]={0,1,1,4,1};
        bool okAny=false;int shares[17];
        for(int i=0;i<v-1;i++)shares[i]=graph(K,i);
        for(int q=0;q<int(bit_width(unsigned(support)));q++){
          int co=multiplicity[q];
          for(int mode=0;mode<=1;mode++){
            // At the first endpoint, any other peak at the maximal codegree
            // has no larger link weight. At the second use the universal ceiling.
            using Pay=array<int,rates>;array<array<Pay,6>,17> value;
            for(auto& flags:value)for(auto& k:flags)k.fill(-100000);
            for(int j=0;j<v-1;j++)for(auto [d,w,b]:pay[shares[j]]){
              if(d==14&&(multiplicity[j]>co||(mode==1&&multiplicity[j]==co&&w>weight)))continue;
              for(int t=0;t<rates;t++)value[j][d-9][t]=max(value[j][d-9][t],ra[t]*w+rb[t]*b);}
            for(int h=v==17?2:4;h<=(v==17?15:9);h++){
              int z=14*h/55,r=14*h%55;
              if(55*z*(z-1)/2+r*z>co*h*(h-1)/2)continue;
              array<int,17> flags;flags.fill(0);bool invalid=false;
              for(int j=0;j<v-1;j++){for(int g=0;g<6;g++)if(value[j][g][0]>=0&&(j!=q||g==5))flags[j]|=1<<g;if(!flags[j])invalid=true;}
              int deficit=14*v-220,nh=h-1;
              bool changed=true;while(changed&&!invalid){
                changed=false;
                for(auto f:faces)for(int j=0;j<3;j++){
                  int i=f.site[j],m=flags[i]&bank[f.table[j]].possible[flags[f.site[(j+1)%3]]][flags[f.site[(j+2)%3]]];
                  if(m!=flags[i]){flags[i]=m;changed=true;if(!m)invalid=true;}}
                if(invalid)break;
                int los=0,his=0,lowh=0,highh=0;
                for(int i=0;i<v-1;i++){los+=6-bit_width(unsigned(flags[i]));his+=5-countr_zero(unsigned(flags[i]));lowh+=flags[i]==32;highh+=bool(flags[i]&32);}
                if(los>deficit||his<deficit||lowh>nh||highh<nh){invalid=true;break;}
                for(int i=0;i<v-1;i++)for(int m=flags[i],local=flags[i];m;m&=m-1){
                  int g=countr_zero(unsigned(m));
                  if(los-(6-int(bit_width(unsigned(local))))+5-g>deficit||his-(5-countr_zero(unsigned(local)))+5-g<deficit||
                     lowh-int(local==32)+int(g==5)>nh||highh-int(bool(local&32))+int(g==5)<nh){
                    flags[i]&=~(1<<g);changed=true;if(!flags[i])invalid=true;}}
                if(invalid||changed)continue;
                // Conditional per-site maximum via two integer knapsacks.
                constexpr int bad=-1000000;using Layer=array<array<int,16>,34>;
                array<Layer,18> left,right;
                for(int t=0;t<rates&&!invalid;t++){
                  for(int j=0;j<v;j++)for(int a=0;a<=deficit;a++){left[j][a].fill(bad);right[j][a].fill(bad);}
                  left[0][0][0]=right[v-1][0][0]=0;
                  auto step=[&](Layer& to,const Layer& from,int j){
                    for(int m=flags[j];m;m&=m-1){int g=countr_zero(unsigned(m)),l=5-g,x=(g==5),w=value[j][g][t];
                      for(int a=l;a<=deficit;a++)for(int b=x;b<=nh;b++)if(from[a-l][b-x]>=0)
                        to[a][b]=max(to[a][b],from[a-l][b-x]+w);}};
                  for(int j=0;j<v-1;j++){step(left[j+1],left[j],j);step(right[v-2-j],right[v-1-j],v-2-j);}
                  int cost=ra[t]*(11952-weight)+rb[t]*(216*14-weight);
                  if(left[v-1][deficit][nh]<cost){invalid=true;break;}
                  for(int j=0;j<v-1;j++)for(int m=flags[j];m;m&=m-1){int g=countr_zero(unsigned(m)),l=5-g,x=g==5;
                    int top=bad;for(int a=0;a+l<=deficit;a++)for(int b=0;b+x<=nh;b++)
                      top=max(top,left[j][a][b]+right[j+1][deficit-a-l][nh-b-x]+value[j][g][t]);
                    if(top<cost){flags[j]&=~(1<<g);changed=true;if(!flags[j])invalid=true;}}
                }
              }
              if(!invalid){out<<root<<' '<<q<<' '<<mode<<' '<<h;for(int i=0;i<v-1;i++)out<<' '<<flags[i];out<<'\n';okAny=true;}
            }
          }
        }
        cout<<root<<" admissible "<<okAny<<endl;
    }
    assert(index==200);
}
