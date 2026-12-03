// Physical point links admitting the degree labels of the actual seventeen other sites.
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
using namespace std;using Triple=array<int,3>;using Hist=array<int,9>;using Domains=array<int,17>;
int cap(int sum){return sum<19?0:min(6,sum-17);}
struct Face{Triple site,tag;int code,token;};
struct Point{int d,id,w;vector<Face> faces;Domains counts{};array<Domains,17> shared{};};
int main(int argc,char**argv){
    assert(argc==6);ifstream f(argv[1]),tf(argv[2]),words(argv[3]),cases(argv[4]);string prefix=argv[5];assert(f&&tf&&words&&cases);
    map<array<int,4>,int> token;array<int,4> t;while(tf>>t[0]>>t[1]>>t[2]>>t[3]){int pos=token.size();token[t]=pos;}
    map<int,vector<Triple>> raw;int d;Triple mark,grade;
    while(words>>d>>mark[0]>>mark[1]>>mark[2]>>grade[0]>>grade[1]>>grade[2]){
        int code=512*d+64*mark[0]+8*mark[1]+mark[2];
        raw[code].push_back(grade);
    }
    vector<Point> points;string line;map<int,int> seq;
    while(getline(f,line)){
        istringstream row(line);row>>d;int id=seq[d]++;if(d<8||d>16)continue;vector<int>K(d);int used=0;
        for(int&v:K){row>>v;used|=v;}if(popcount(unsigned(used))>17)continue;
        Point p{d,id,0};for(int e:K){
            Face r{};int j=0,sum=0,repeat=0;
            for(int z=e;z;z&=z-1){
                int b=z&-z,q=countr_zero(unsigned(b)),v=0;for(int g:K)if(e!=g)v+=((g&e)==b)+4*((g&e)==(e^b));
                r.site[j]=q;r.tag[j++]=v;++p.counts[q];sum+=v/4+v%4;repeat+=v/4;
            }
            p.w+=3*(2*d-1-sum)-repeat;r.code=512*d+64*r.tag[0]+8*r.tag[1]+r.tag[2];
            auto z=r.tag;sort(z.begin(),z.end());r.token=token.at({d,z[0],z[1],z[2]});p.faces.push_back(r);
            for(int x:r.site)for(int y:r.site)if(x!=y)p.shared[x][y]++;
        }points.push_back(move(p));
    }
    int caseId;Hist h{};
    while(cases>>caseId){
        for(int&v:h)cases>>v;int lp;cases>>lp;set<int> eight;while(lp--){int v;cases>>v;eight.insert(v);}
        int rp;cases>>rp;set<int> top;while(rp--){int v;cases>>v;top.insert(v);}
        map<int,vector<Triple>> available;
        for(auto const& [code,all]:raw)if(h[code/512-8])for(auto a:all){
            Hist c{};++c[code/512-8];for(int v:a)++c[v-8];bool ok=true;
            for(int i=0;i<9;++i)if(c[i]>h[i])ok=false;
            if(ok){for(int&i:a)i=1<<(i-8);available[code].push_back(a);}
        }
        set<vector<int>> records;int pending=0,accepted=0;
        for(auto const& p:points){
            if(!h[p.d-8]||(p.d==8&&!eight.count(p.id))||(p.d==16&&!top.count(p.id)))continue;
            Hist other=h;--other[p.d-8];Domains initial{};
            for(int i=0;i<17;++i)for(int u=0;u<9;++u)if(other[u]&&p.counts[i]<=cap(p.d+u+8))initial[i]|=1<<u;
            int budget=p.d==8?100000000:300;bool found=false;
            auto dfs=[&](auto&& self,Domains D)->bool{
                if(--budget<0)return true;bool changed;
                do{
                    changed=false;auto limit=[&](int i,int m){int z=D[i]&m;changed|=z!=D[i];D[i]=z;return z;};
                    for(int i=0;i<17;++i)if(!D[i])return false;
                    for(int u=0;u<9;++u){int bit=1<<u,hit=0,certain=0;for(int z:D){hit+=bool(z&bit);certain+=z==bit;}
                        if(hit<other[u]||certain>other[u])return false;
                        for(int i=0;i<17;++i)if(D[i]&bit&&D[i]!=bit){
                            if(hit==other[u]&&!limit(i,bit))return false;
                            if(certain==other[u]&&!limit(i,~bit))return false;
                        }
                    }
                    for(auto& r:p.faces){Triple seen{};for(auto a:available[r.code]){
                            bool ok=true;for(int j=0;j<3;++j)if(!(a[j]&D[r.site[j]]))ok=false;
                            if(ok)for(int j=0;j<3;++j)seen[j]|=a[j];
                        }
                        for(int j=0;j<3;++j)if(!limit(r.site[j],seen[j]))return false;
                    }
                    for(int i=0;i<17;++i)for(int j=0;j<i;++j)if(p.shared[i][j]){
                        int maxI=7+bit_width(unsigned(D[i])),maxJ=7+bit_width(unsigned(D[j]));int x=0,y=0;
                        for(int u=0;u<9;++u){if(cap(maxI+8+u)>=p.shared[i][j])y|=1<<u;if(cap(maxJ+8+u)>=p.shared[i][j])x|=1<<u;}
                        if(!limit(i,x)||!limit(j,y))return false;
                    }
                }while(changed);
                int b=-1;for(int i=0;i<17;++i)if(p.counts[i]&&popcount(unsigned(D[i]))>1)
                    if(b<0||make_pair(popcount(unsigned(D[i])),-p.counts[i])<make_pair(popcount(unsigned(D[b])),-p.counts[b]))b=i;
                if(b<0){
                    found=true;if(p.d!=8)return true;
                    vector<int> rec{p.d,p.w};
                    for(auto& r:p.faces){Triple a{};for(int j=0;j<3;++j)a[j]=8*(8+countr_zero(unsigned(D[r.site[j]])))+r.tag[j];
                        sort(a.begin(),a.end());int tk=p.d;for(int z:a)tk=256*tk+z;rec.push_back(tk);}
                    sort(rec.begin()+2,rec.end());records.insert(move(rec));return false;
                }
                for(int v=D[b];v;v&=v-1){auto next=D;next[b]=v&-v;if(self(self,next))return true;}return false;
            };
            bool take=dfs(dfs,initial);
            if(p.d==8){assert(budget>=0);continue;}
            if(!take)continue;++accepted;pending+=!found;vector<int> record{p.d,p.w};
            for(auto& r:p.faces)record.push_back(r.token);sort(record.begin()+2,record.end());records.insert(move(record));
        }
        ofstream out(prefix+to_string(caseId)+".txt");assert(out);for(auto& r:records){for(int x:r)out<<x<<' ';out<<'\n';}
        cout<<"inventory "<<caseId<<" records "<<records.size()<<" retained normal shapes "<<accepted<<" budget overapproximations "<<pending<<endl;
    }
}
