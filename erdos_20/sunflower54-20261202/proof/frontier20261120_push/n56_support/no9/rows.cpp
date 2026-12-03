// Exact simultaneous corner signatures of a row, under only size-55/56 assumptions.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Row=array<uint16_t,4>;
int main(int argc,char** argv){
    if(argc!=6&&argc!=7)return 2;
    int cutoff=argc==7?stoi(argv[6]):6;
    int N=stoi(argv[1]),cap=stoi(argv[2]),D=stoi(argv[3]);ifstream in(argv[4]);ofstream out(argv[5],ios::binary);
    if(!in||!out||N<55||N>56||cap>20||D>20)return 3;
    map<array<int,3>,vector<pair<int,int>>> data;array<int,3> t;int d,index=0;
    while(in>>d>>t[0]>>t[1]>>t[2]){
        if(d<=cap)data[t].emplace_back(d,index);
        index++;
    }
    set<Row> rows;set<int> seen;
    for(int marks=0;marks<16;marks++)for(int code=0;code<4096;code++){
        if(seen.count(marks*4096+code))continue;
        int h[4],edge[4][4]={},pair[4][4]={};int T=popcount(unsigned(marks)),ne=0,z=0;
        for(int i=0;i<4;i++)h[i]=marks>>i&1;
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
            int n=(code>>(2*z++))&3;ne+=n;edge[i][j]=edge[j][i]=n;pair[i][j]=pair[j][i]=1+T-h[i]-h[j]+n;
        }
        array<int,4> perm{0,1,2,3};
        do{
            int m=0,c=0,jx=0;for(int i=0;i<4;i++){
                m|=h[perm[i]]<<i;
                for(int j=i+1;j<4;j++)c|=edge[perm[i]][perm[j]]<<(2*jx++);
            }
            seen.insert(m*4096+c);
        }while(next_permutation(perm.begin(),perm.end()));
        array<vector<std::pair<int,int>>,4> choices;array<int,4> deg{};Row row;
        for(int i=0;i<4;i++){
            int loc=1+T-h[i],k=0;array<int,3> sig;
            for(int j=0;j<4;j++)if(j!=i){loc+=edge[i][j];sig[k++]=4*h[j]+edge[i][j];}
            sort(sig.begin(),sig.end());
            for(auto [dd,id]:data[sig])if(dd>=loc&&dd-loc<=8)choices[i].emplace_back(dd,id);
        }
        auto visit=[&](auto&& self,int i,int sum)->void{
            if(i==4){
                if(*min_element(deg.begin(),deg.end())>cutoff)return;
                if(*max_element(deg.begin(),deg.end())>=19&&count_if(deg.begin(),deg.end(),[](int a){return a>=18;})>1)return;
                int delta=N+3+2*T+ne-sum;
                if(delta<0||delta>D)return;
                for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)if(deg[a]+deg[b]-pair[a][b]<N-delta-19)return;
                // At most one degree-19-or-20 point exists in any family larger than 54.
                if(count_if(deg.begin(),deg.end(),[](int a){return a>=19;})>1)return;
                for(int p=0;p<4;p++){
                    int u=sum-deg[p]+1+h[p];for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)if(a!=p&&b!=p)u-=pair[a][b];
                    if(u<N-delta-8)return;
                }
                auto key=row;sort(key.begin(),key.end());rows.insert(key);return;
            }
            for(auto [dd,id]:choices[i]){
                if(i==3&&dd>cutoff&&*min_element(deg.begin(),deg.begin()+3)>cutoff)continue;
                bool ok=true;for(int j=0;j<i;j++)if(dd+deg[j]-pair[i][j]<N-D-19)ok=false;
                if(ok){deg[i]=dd;row[i]=id;self(self,i+1,sum+dd);}
            }
        };
        visit(visit,0,0);
    }
    for(auto& row:rows)out.write(reinterpret_cast<const char*>(row.data()),sizeof(row));
    cout<<"members "<<N<<" maximum point degree "<<cap<<" maximum disjoint mates "<<D<<" root mark patterns "<<seen.size()<<" distinct rows "<<rows.size()<<endl;
    return seen.size()!=65536;
}
