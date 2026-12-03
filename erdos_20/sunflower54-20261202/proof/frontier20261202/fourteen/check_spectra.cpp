// Independently rebuild the local domains from triples and verify integer prices.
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
using Grade=array<int,6>;using Token=array<int,4>;using I=int64_t;
struct Star {int g,weight;vector<int> tokens;};
struct Row {array<uint16_t,4> tokens;Grade grades{};int deficit;};
struct Cert {I scale,eta;map<int,I>z;};
int main(int argc,char**argv){
  assert(argc==6);int v=stoi(argv[1]);string dir=argv[2];ifstream tf(dir+"/tokens.txt"),kf(dir+"/all_links.txt"),rf(argv[3],ios::binary),pf(argv[4]),cf(argv[5]);assert(tf&&kf&&rf&&pf&&cf);
  map<Token,int> vocab;vector<int> singleton,score,degree;Token t;
  while(tf>>t[0]>>t[1]>>t[2]>>t[3]){
    int rep=0,dbl=0;for(int j=1;j<4;j++){rep+=t[j]/4;dbl+=t[j]%4;}
    int u=t[0]-1-rep-dbl;vocab[t]=degree.size();degree.push_back(t[0]);singleton.push_back(u);score.push_back(3*(t[0]+u)-rep);
  }
  int n=degree.size();vector<Star>S;vector<Row>R;set<vector<int>>seen;
  for(string line;getline(kf,line);){istringstream s(line);int d,a; s>>d;if(d<9||d>14)continue;
    vector<int> K;unsigned support=0;while(s>>a){K.push_back(a);support|=a;}if(bit_width(support)>=unsigned(v))continue;
    int w=0;vector<int> tt;for(int f:K){Token id{d,0,0,0};int j=1;
      for(int m=f;m;m&=m-1){int bit=m&-m;for(int g:K)id[j]+=((g&f)==bit)+4*((g&f)==(f^bit));++j;}
      sort(id.begin()+1,id.end());int it=vocab.at(id);tt.push_back(it);w+=score[it];
    }sort(tt.begin(),tt.end());if(seen.insert(tt).second)S.push_back({d-9,w,tt});
  }
  vector<array<int,4>>bad;string label;while(pf>>t[0]>>t[1]>>t[2]>>t[3]>>label)bad.push_back(t);
  array<uint16_t,4> rr;
  while(rf.read(reinterpret_cast<char*>(rr.data()),sizeof(rr))){
    Grade nums{};Token u;int val=0;bool ok=true;
    for(int i=0;i<4;i++){int x=rr[i],d=degree.at(x);if(d<9||d>14){ok=false;break;}++nums[d-9];u[i]=singleton[x];val+=score[x];}
    if(!ok)continue;assert(val%6==0);int g=56-val/6;
    sort(u.begin(),u.end(),greater<>());
    if(u[0]+u[1]+u[2]+2*g>60||u[1]>=8||u[0]+u[1]>16)continue;
    if(g==19&&((u[0]>=8&&u[1]>=7&&u[2]>=7)||(u[0]>=10&&u[1]>=6&&u[2]>=6)||(u[0]>=9&&u[1]>=7&&u[2]>=6)))continue;
    for(auto[a,b,c,e]:bad)if(g==e&&u[0]>=a&&u[1]>=b&&u[2]>=c)ok=false;
    if(ok){assert(g>=0&&g<=20);R.push_back({rr,nums,20-g});}
  }
  map<Grade,Cert> certs;Grade p;
  while(cf>>p[0]>>p[1]>>p[2]>>p[3]>>p[4]>>p[5]){
    Cert c;int k;cf>>c.scale>>c.eta>>k;assert(c.eta<=c.scale&&c.scale>0);
    while(k--){int idx;I z;cf>>idx>>z;assert(idx>=0&&idx<n&&abs(z)<100000000000LL);c.z[idx]=z;}
    certs[p]=c;
  }
  auto test=[&](Grade p)->pair<int,I>{
    vector<const Star*> s;vector<const Row*> r;
    for(auto &x:S)if(p[x.g])s.push_back(&x);
    for(auto &x:R){bool good=true;for(int k=0;k<6;k++)if(x.grades[k]>p[k])good=false;if(good)r.push_back(&x);}
    int D=0;
    for(;;){
      size_t before=s.size()+r.size();if(r.empty()||s.empty())return {0,0};Grade cap{};
      for(auto x:s)cap[x->g]=max(cap[x->g],x->weight);
      int up=0;for(int j=0;j<6;j++){if(p[j]&&!cap[j])return {0,0};up+=p[j]*cap[j];}
      if(up<11952)return {0,0};D=2*((up-11880)/12);
      erase_if(s,[&](auto x){return up-cap[x->g]+x->weight<11952;});
      vector<bool>exists(n);for(auto x:s)for(int t:x->tokens)exists[t]=true;
      erase_if(r,[&](auto y){for(int t:y->tokens)if(!exists[t])return true;return false;});
      vector<int>low(n,100);for(auto y:r)for(int t:y->tokens)low[t]=min(low[t],y->deficit);
      auto cost=[&](auto x){int c=0;for(int t:x->tokens)c+=low[t];return c;};
      erase_if(s,[&](auto x){return cost(x)>D;});
      Grade best;best.fill(-100000);
      for(auto x:s)best[x->g]=max(best[x->g],2*x->weight-3*cost(x));
      int bound=0;for(int j=0;j<6;j++)bound+=p[j]*best[j];
      if(bound<23760)return {0,0};
      erase_if(s,[&](auto x){return bound-best[x->g]+2*x->weight-3*cost(x)<23760;});
      if(before==s.size()+r.size())break;
    }
    if(const char* settings=getenv("SPECTRUM_DOMAIN_EXPORT")){
      istringstream cmd(settings);string out;Grade target;cmd>>out;for(int&x:target)cmd>>x;
      if(target==p){ofstream stars(out+".stars"),rows(out+".rows");assert(stars&&rows);
        for(auto x:s){for(int t:x->tokens)stars<<t<<' ';stars<<'\n';}
        for(auto y:r){for(int t:y->tokens)rows<<t<<' ';rows<<'\n';}
      }
    }
    if(!certs.contains(p))return {2,D};
    auto c=certs.at(p);array<I,6> top;top.fill(INT64_MIN/64);I row=INT64_MIN/64;
    for(auto x:s){I gain=c.scale*x->weight;for(int t:x->tokens)gain-=c.z[t];top[x->g]=max(top[x->g],gain);}
    for(auto y:r){I gain=-6*c.eta*y->deficit;for(int t:y->tokens)gain+=c.z[t];row=max(row,gain);}
    I U=72*c.eta+55*row-11952*c.scale;for(int g=0;g<6;g++)U+=p[g]*top[g];
    assert(U<0);return {1,U};
  };
  cout<<"input physical stars "<<S.size()<<" row types "<<R.size()<<" supplied certificates "<<certs.size()<<'\n';
  for(int h=2;h<=(v==18?9:15);++h){int cnt[3]{},topD=0;I maxmargin=INT64_MIN;
    auto visit=[&](auto&&self,int g,int used,int tot)->void{
      if(g==5){if(used+h!=v||tot+14*h!=220)return;p[5]=h;auto [how,value]=test(p);++cnt[how];
        if(how==1)maxmargin=max(maxmargin,value);if(how==2)topD=max(topD,int(value));return;}
      for(int i=0;i<=v-h-used;i++){if(g==0&&h<4&&i)break;p[g]=i;self(self,g+1,used+i,tot+(9+g)*i);}
    };visit(visit,0,0,0);cout<<"h "<<h<<" immediate "<<cnt[0]<<" strict "<<cnt[1]<<" unclosed "<<cnt[2]<<" maximum live D "<<topD;
    if(cnt[1])cout<<" closest signed margin "<<maxmargin;cout<<endl;
  }
}
