// Conditional integer bound from residuals at physical sites and row prices.
#define main local_scalar_entry
#include "anchor_colors18.cpp"
#undef main
using LL=long long;constexpr LL minusInf=-4000000000000000LL;
using Tok=array<int,4>;using Dom=array<int,6>;
struct Role{int kind,n;Dom labels;auto operator<=>(const Role&)const=default;};
struct Star{int d,w;LL residual;vector<int> ts;vector<Role> roles;};
struct Candidate{int degree,weight;LL residual;Role mark;};
int main(int argc,char**argv){
 if(argc!=6)throw logic_error("expected D endpoint_prices price file exclusions and margins");
 int D=stoi(argv[1]);if(D!=15)throw logic_error("depends on the maximum-15 inventory");
 int high=D,low=7;constexpr int hiCount=12,maxDelta=52;
 ifstream margin(argv[5]);map<int,LL> margins;for(int j;margin>>j;){LL u;margin>>u;margins.emplace(j,u);}
 if(margins.size()!=22)throw logic_error("incomplete even deficit range 10..52");
 ifstream price(argv[3]);LL scale,W,H,B;int nt,edges;
 if(!(price>>scale>>W>>H>>B>>nt>>edges)||W<0||(D<16&&H>0))throw logic_error("invalid price table");
 map<Tok,int> tix;vector<LL> z;vector<int> pointScore;for(int i=0;i<nt;i++){Tok t;LL v;price>>t[0]>>t[1]>>t[2]>>t[3]>>v;tix[t]=i;z.push_back(v);int doubles=0,singles=t[0]-1;
 for(int j=1;j<=3;j++){doubles+=t[j]/4;singles-=t[j]/4+t[j]%4;}pointScore.push_back(3*(t[0]+singles)-doubles);}
 vector<vector<LL>> rowPrice(nt,vector<LL>(nt,minusInf));vector<bool> alive(nt);
 for(int j=0;j<edges;j++){int a,b;LL v;price>>a>>b>>v;rowPrice[a][b]=v;alive[a]=alive[b]=true;}
 if(!price)throw logic_error("incomplete table");
 ifstream ix(argv[2]);if(!ix)throw logic_error("endpoint index");set<int> noMate;for(int j;ix>>j;)noMate.insert(j);
 ifstream excluded(argv[4]);if(!excluded)throw logic_error("missing maximum-root exclusions");
 set<int> forbiddenTies;for(int j;excluded>>j;)forbiddenTies.insert(j);
 // The independent catalogue contains every actual sorted list of tokens; use
 // this to check the physical extraction down to the token of each root row.
 ifstream rawstars("../../frontier20261120_push/next/stars.txt");set<vector<int>> starCatalogue;
 for(string l;getline(rawstars,l);){istringstream is(l);vector<int>a;for(int x;is>>x;)a.push_back(x);if(a[0]>=low&&a[0]<=D)starCatalogue.insert(a);}
 vector<Star> roots;map<int,map<tuple<int,int,Role,bool,bool>,LL>> bank;
 ifstream links("all_links.txt");int checked=0;
 for(string line;getline(links,line);){
   istringstream is(line);int d;is>>d;if(d>D||d<low)continue;vector<int> f;int total=0;
   for(int x;is>>x;){f.push_back(x);total|=x;}int span=bit_width(unsigned(total));
   if(span>=V){if(d==D)roots.push_back({0,0,0,{},{}});continue;}
   auto l=readLocal(f);Star st{d,l.w,0,{},{}};bool ok=true;
   for(int r:f){
     Tok key={d,0,0,0};vector<int> sites;
     for(int v=r;v;v&=v-1)sites.push_back(v&-v);
     for(int o:f)if(o!=r){
       int common=r&o;
       for(int i=0;i<3;i++){key[i+1]+=common==sites[i];key[i+1]+=4*(common==(r^sites[i]));}
     }
     sort(key.begin()+1,key.end());int ti=tix.at(key);st.ts.push_back(ti);ok&=alive[ti];
   }
   auto sorted=st.ts;sort(sorted.begin(),sorted.end());vector<int> ck{d,span,l.w};ck.insert(ck.end(),sorted.begin(),sorted.end());
   if(!starCatalogue.count(ck))throw logic_error("inconsistency with independently generated star tokens");checked++;
   if(ok){
     st.residual=scale+W*st.w-H*(d==D);for(int t:st.ts)st.residual-=z[t];
     for(int j=0;j<span;j++){Role role{l.marks[j].kind,0,{}};
       for(int a=0;a<d;a++)if(f[a]>>j&1)role.labels[role.n++]=st.ts[a];
       sort(role.labels.begin(),role.labels.begin()+role.n);st.roles.push_back(role);
     }
     if(d<=high){
       auto store=[&](Role r){auto& t=bank[r.kind];auto key=make_tuple(d,l.w,r,d==D&&forbiddenTies.count(roots.size()),d==D&&noMate.count(roots.size()));
           auto it=t.find(key);if(it==t.end())t.emplace(key,st.residual);else it->second=max(it->second,st.residual);};
       for(auto r:st.roles)store(r);
       if(span<17)store(Role{0,0,{}});
     }
   }
   if(d==D)roots.push_back(ok?st:Star{0,0,0,{},{}});
 }
 int removed=0;map<pair<Role,Role>,LL> permCache;
 auto matched=[&](Role a,Role b){
    auto key=make_pair(a,b);auto it=permCache.find(key);if(it!=permCache.end())return it->second;
    LL best=minusInf;if(a.n==b.n)do{
       LL s=0;bool yes=true;for(int j=0;j<a.n;j++){LL v=rowPrice[a.labels[j]][b.labels[j]];if(v==minusInf){yes=false;break;}s+=v;}
       if(yes)best=max(best,s);
    }while(next_permutation(b.labels.begin(),b.labels.begin()+b.n));
    permCache.emplace(key,best);return best;
 };
 for(int ri=0;ri<int(roots.size());ri++){
    auto& st=roots[ri];if(st.d==0){removed++;cout<<ri<<" infeasible individual star closed\n";continue;}
    bool isolated=D==14&&noMate.count(ri);
    while(st.roles.size()<17)st.roles.push_back(Role{0,0,{}});
    using Offer=array<LL,4>;
    map<Role,vector<Offer>> candidates;
    for(auto& r:st.roles)if(!candidates.count(r)){
       auto& out=candidates[r];map<tuple<int,int,int>,LL> best;
       for(auto& [key,res]:bank[r.kind]){
          const auto& [d,w,other,banned,banAdjacent]=key;
          if(d==D&&(w>st.w||(isolated&&r.n)||(w==st.w&&(banned||(r.n&&banAdjacent)))))continue;
          LL mx=matched(r,other);if(mx==minusInf)continue;int local=0;
          for(int j=0;j<other.n;j++)local+=pointScore[other.labels[j]];
          auto key2=make_tuple(d,w,local);auto it=best.find(key2);LL v=3*res+mx;
          if(it==best.end())best.emplace(key2,v);else it->second=max(it->second,v);
       }
       for(auto [k,v]:best){auto [d,w,l]=k;out.push_back({d,w,l,v});}
    }
    int deficit=high*17-(224-D);using State=array<LL,hiCount>;State none;none.fill(minusInf);
    array<array<LL,maxDelta+1>,hiCount+1> finalUpper,gl,local;
    for(auto& u:finalUpper)u.fill(1000000000000000000LL);
    for(auto& u:gl)u.fill(0);for(auto& u:local)u.fill(0);
    for(LL beta:{0LL,-600000LL,-150000LL,-50000LL,-10000LL,10000LL,50000LL,150000LL,600000LL}){
     for(LL lam:{0LL,-500000LL,-250000LL,-150000LL,-75000LL,-25000LL,25000LL,75000LL,150000LL,400000LL}){
      map<Role,array<LL,18>> options;
      for(auto& [r,offers]:candidates){auto& cap=options[r];cap.fill(minusInf);
         for(auto [d,w,l,v]:offers)cap[d]=max(cap[d],v+3*(lam*w+beta*l));}
      vector<State> dp(deficit+1,none),next;dp[0][0]=0;
      for(auto& r:st.roles){next.assign(deficit+1,none);auto& cap=options.at(r);
       for(int d=low;d<=high;d++)if(cap[d]!=minusInf)for(int k=0;k+high-d<=deficit;k++)for(int c=0;c<hiCount;c++)if(dp[k][c]!=minusInf){
          int u=c+(d==D);if(u>=hiCount)continue;next[k+high-d][u]=max(next[k+high-d][u],dp[k][c]+cap[d]);
       }dp.swap(next);
      }
      for(int h=1;h<=hiCount;h++)for(auto [delta,fixedRows]:margins){
        LL bnd=dp[deficit][h-1];if(bnd!=minusInf)bnd+=3*(fixedRows+H*h-(12432+6*delta)*(W+lam)+st.residual+lam*st.w-beta*(222*D-st.w)-min(0LL,beta)*6*delta);
        if(bnd<finalUpper[h][delta]){finalUpper[h][delta]=bnd;gl[h][delta]=lam;local[h][delta]=beta;}
      }
     }
    }
    int viable=0;
    for(int h=1;h<=hiCount;h++)for(auto [delta,baseline]:margins){
        auto b=finalUpper[h][delta];bool alive=b>=54*scale;viable+=alive;
        cout<<"root "<<ri<<" W "<<st.w<<" h "<<h<<" delta "<<delta<<" upper "<<b<<" required "<<54*scale<<" lambda "<<gl[h][delta]<<" beta "<<local[h][delta]<<" "<<(alive?"unresolved":"closed")<<'\n';
    }
    cout<<"end-root "<<ri<<" retained "<<viable<<endl;removed+=viable==0;
 }
 cout<<"maximum "<<D<<" checked raw stars "<<checked<<" root domain "<<roots.size()<<" roots fully closed "<<removed<<endl;
}
