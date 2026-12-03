// Independent integer checker: reconstruct full row/point domains from the original binary catalogue.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;using LL=long long;using Row=array<uint16_t,4>;using Ns=array<int,8>;
struct Site{int d,W;vector<int> words;};
struct Token{int d,u,score;};
int main(int argc,char**argv){
 if(argc!=2)return 2;
 ifstream tm("../../frontier20261120_push/next/tokens.txt"),ss("../../frontier20261120_push/next/stars.txt");
 ifstream raw("../support26/all56_cap18.bin",ios::binary),cases("../structure/opposite_pair_cases.txt");
 ifstream query(argv[1]);assert(tm&&ss&&raw&&cases&&query);
 vector<Token>T;int d,a,b,c,g;
 while(tm>>d>>a>>b>>c){int tr=a/4+b/4+c/4,us=d-1-tr-a%4-b%4-c%4;T.push_back({d,us,3*(d+us)-tr});}
 vector<Site> models;for(string l;getline(ss,l);){istringstream in(l);int d,span,w;in>>d>>span>>w;if(d<8||d>15||span>17)continue;
  vector<int>ts;for(int t;in>>t;)ts.push_back(t);assert((int)ts.size()==d);models.push_back({d,w,ts});}
 vector<array<int,3>> bad[21];string name;while(cases>>a>>b>>c>>g>>name)bad[g].push_back({a,b,c});
 set<Row> uniq;Row r;
 while(raw.read(reinterpret_cast<char*>(r.data()),sizeof(r))){int sc=0;array<int,4> u,ds;
  for(int i=0;i<4;i++){auto t=T[r[i]];ds[i]=t.d;u[i]=t.u;sc+=t.score;}
  sort(ds.begin(),ds.end());if(ds[0]<8||ds[3]>15||ds[0]+ds[1]<19)continue;
  assert(sc%6==0);int g=57-sc/6;if(g<0||g>20)continue;
  sort(u.begin(),u.end());if(u[2]>=8||u[3]+u[2]>16||u[1]+u[2]+u[3]+2*g>(g==20?60:59))continue;
  bool fail=false;for(auto b:bad[g])if(u[3]>=b[0]&&u[2]>=b[1]&&u[1]>=b[2])fail=true;if(fail)continue;
  sort(r.begin(),r.end());uniq.insert(r);
 }vector<Row> all(uniq.begin(),uniq.end());int h,nq,nz;assert(query>>h>>nq>>nz);
 vector<vector<LL>> z(nz,vector<LL>(T.size()));for(auto&y:z)for(auto& x:y)assert(query>>x);
 set<Ns> seen;int closed=0;
 for(int qi=0;qi<nq;qi++){int zi;Ns nums;for(int& k:nums)query>>k;query>>zi;assert(zi>=0&&zi<nz&&nums[7]==h&&seen.insert(nums).second);
  int sc=0,sn=0;for(int j=0;j<8;j++){sc+=(8+j)*nums[j];sn+=nums[j];}assert(sc==224&&sn==18&&nums[0]+nums[1]<=5);
  vector<int>pr;vector<Row>rr;for(int i=0;i<(int)models.size();i++)if(nums[models[i].d-8])pr.push_back(i);
  for(auto r:all){Ns local{};bool ok=true;for(int u:r){int j=T[u].d-8;if(++local[j]>nums[j])ok=false;}if(ok)rr.push_back(r);}
  for(;;){vector<bool>active(T.size());for(auto r:rr)for(int t:r)active[t]=true;
   erase_if(pr,[&](int i){for(int t:models[i].words)if(!active[t])return true;return false;});active.assign(T.size(),false);
   for(int i:pr)for(int t:models[i].words)active[t]=true;
   if(!erase_if(rr,[&](const auto&r){for(int t:r)if(!active[t])return true;return false;}))break;
  }
  const auto&y=z[zi];LL rb=-1000000000000;array<LL,8> upper;upper.fill(-1000000000000);
  for(int i:pr){auto&m=models[i];LL v=100000LL*m.W;for(int t:m.words)v-=y[t];upper[m.d-8]=max(upper[m.d-8],v);}
  for(auto r:rr){LL s=0;for(int t:r)s+=y[t];rb=max(rb,s);}
  LL result=56*rb;for(int k=0;k<8;k++)result+=nums[k]*upper[k];bool success=result<1249200000LL;
  cout<<qi<<" raw stars "<<pr.size()<<" rows "<<rr.size()<<" upper "<<result<<" closed "<<success<<'\n';closed+=success;
 }
 cout<<"replayed maximum15 multiplicity "<<h<<" domains "<<nq<<" closed "<<closed<<" raw eligible row types "<<all.size()<<endl;
}
