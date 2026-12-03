struct Fiber {Mask t;int weight,degree=0;};
int packing(const Rows& traces,const Rows rooted[2],const Rows& shared,int bound){
 Rows known=shared;
 known.insert(known.end(),rooted[0].begin(),rooted[0].end());
 known.insert(known.end(),rooted[1].begin(),rooted[1].end());
 auto cap=[&](Mask s){int d=cardinal(s),v=d==1?20:d==2?6:2;for(auto r:known)v-=((r&s)==s);return max(0,v);};
 vector<Fiber> f;
 for(auto t:traces){
  if(!t)return bound;
  int wt=cardinal(t)==4?1:cap(t);if(wt)f.push_back({t,wt});
 }
 int n=f.size();vector<vector<bool>> clash(n,vector<bool>(n));
 for(int i=0;i<n;++i)for(int j=0;j<i;++j)if(cardinal(f[i].t)==4 || cardinal(f[j].t)==4){
  Mask a=f[i].t,b=f[j].t,k=a&b;bool bad=false;
  for(auto r:known)if((a&r)==k && (b&r)==k){bad=true;break;}
  if(bad){clash[i][j]=clash[j][i]=true;++f[i].degree;++f[j].degree;}
 }
 auto color=[&](const vector<bool>& active){
  int ans=0;for(int i=0;i<n;++i)if(active[i])ans+=f[i].weight;
  vector<int> order;for(int i=0;i<n;++i)if(active[i])order.push_back(i);
  for(int mode=0;mode<4;++mode){
   sort(order.begin(),order.end(),[&](int i,int j){
    if(mode%2==0 && f[i].weight!=f[j].weight)return f[i].weight>f[j].weight;
    if(f[i].degree!=f[j].degree)return mode<2?f[i].degree>f[j].degree:f[i].degree<f[j].degree;
    return i<j;
   });
   vector<vector<int>> bins;vector<int> costs;
   for(auto i:order){
    int best=-1,delta=f[i].weight;
    for(int b=0;b<(int)bins.size();++b){
     int add=max(0,f[i].weight-costs[b]);if(add>delta)continue;
     bool ok=true;for(int j:bins[b])if(!clash[i][j]){ok=false;break;}
     if(ok && (best<0 || add<delta)){delta=add;best=b;if(add==0)break;}
    }
    if(best<0){bins.push_back({i});costs.push_back(f[i].weight);}
    else {bins[best].push_back(i);costs[best]+=delta;}
   }
   int sum=0;for(auto x:costs)sum+=x;ans=min(ans,sum);
  }
  return ans;
 };
 vector<bool> active(n,true);
 int paid=0;
 for(;;){
  int coloring=color(active);bound=min(bound,paid+coloring);
  if(bound<threshold)return bound;
  vector<Mask> resources;
  for(int i=0;i<n;++i)if(active[i])
   for(Mask s=f[i].t;s;s=(s-1)&f[i].t)if(cardinal(s)<4)resources.push_back(s);
  sort(resources.begin(),resources.end());resources.erase(unique(resources.begin(),resources.end()),resources.end());
  int bestGain=0,bestCost=0;Mask best=0;
  for(auto r:resources){
   int cost=cap(r),sum=0;
   for(int i=0;i<n;++i)if(active[i] && (r&f[i].t)==r)sum+=f[i].weight;
   if(sum-cost>bestGain){bestGain=sum-cost;best=r;bestCost=cost;}
  }
  if(!best)break;
  paid+=bestCost;for(int i=0;i<n;++i)if((f[i].t&best)==best)active[i]=false;
 }
 return bound;
}
