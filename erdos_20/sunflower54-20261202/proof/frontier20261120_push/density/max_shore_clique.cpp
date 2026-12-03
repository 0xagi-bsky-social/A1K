#include "shore_clique_search.hpp"
int main(int argc,char**argv){
 auto dir=filesystem::absolute(argv[1]);int k=stoi(argv[2]);long long limit=stoll(argv[3]);int start=argc>4?stoi(argv[4]):0,stop=argc>5?stoi(argv[5]):1000000;
 int b=argc>6?stoi(argv[6]):13;
 vector<array<int,9>> profiles;
 if(argc>7 && string(argv[7])!="-"){
  if(k!=8)return 3;ifstream in(argv[7]);string line;
  while(getline(in,line)){stringstream s(line);int g;s>>g;if(g>b+1)continue;array<int,9>h{},p{};
   for(int j=1;j<=8;j++)s>>h[j];--h[8];for(int j=1;j<=8;j++)for(int i=j;i<=8;i++)p[j]+=h[i];
   profiles.push_back(p);
  }if(profiles.empty())return 4;
 }
 bool three=argc>8&&string(argv[8])=="three";
 bool twins=three||(argc>8&&string(argv[8])=="twins");
 bool local=argc>8&&(string(argv[8])=="local"||string(argv[8])=="local18"||string(argv[8])=="localprice");
 bool exact=three||local||(argc>8&&(string(argv[8])=="couple"||string(argv[8])=="couple18"));
 bool paired=argc>8&&(string(argv[8])=="paired"||string(argv[8])=="couple18"||string(argv[8])=="local18");
 bool enriched=argc>8&&(string(argv[8])=="pack"||exact);
 bool priced=argc>8&&(string(argv[8])=="price"||string(argv[8])=="localprice");
 bool joined=paired||enriched||twins||priced||(argc>8&&string(argv[8])=="join");
 int outer=twins?13:(argc>10?stoi(argv[10]):b);
 bool deep=argc>11&&(string(argv[11])=="deep"||string(argv[11])=="deep13");
 bool fast=deep||(argc>11&&string(argv[11])=="fast");
 if(twins&&b!=(three?11:10))return 8;
 vector<Mask> outside;map<int,int> hidden;unique_ptr<ShoreCapMap> joint;
 unique_ptr<ShoreSignaturePrice> prices;
 if(joined){
  for(Mask a=0;a<(1u<<17);a++)if(popcount(a)==4)outside.push_back(a);
  ifstream caps(dir/("hidden_"+to_string(k)+".txt"));int i,d;
  while(caps>>i>>d)hidden[i]=d;
  if(hidden.empty())return 5;
  joint=make_unique<ShoreCapMap>(dir,k);
  if(priced)prices=make_unique<ShoreSignaturePrice>(dir,k,b,*joint);
 }
 set<int> only;
 if(argc>9&&string(argv[9])!="-"){ifstream rows(argv[9]);int i;while(rows>>i)only.insert(i);if(only.empty())return 6;}
 ifstream f(k<=9?dir/("all_low_"+to_string(k)+".txt"):dir.parent_path()/"stars"/("eligible_"+to_string(k)+".txt"));if(!f)return 2;
 int m=-1;string l;
 while(getline(f,l)){++m;if(m<start||m>=stop||(!only.empty()&&!only.count(m)))continue;stringstream ss(l);vector<Mask> F;Mask z;while(ss>>z)F.push_back(z);
  if(bit_width(*max_element(F.begin(),F.end()))>b)continue;
  if(k==9&&all_of(F.begin(),F.end(),[&](Mask a){return all_of(F.begin(),F.end(),[&](Mask b){return bool(a&b);});}))continue;
  Test t(F,limit,b);t.profiles=profiles;t.outer_board=outer;t.fast=fast;t.deep=deep;
  t.support_floor=deep?(string(argv[11])=="deep13"?13:12):11;if(fast)t.prepare_twins();
  if(joined){t.center_cap=hidden.at(m);t.point_bounds=joint.get();t.price=prices.get();t.ambient=make_unique<ShoreEnvironment>(outside,F,15u<<13,t.center_cap-k);
   t.ambient->packing=paired||enriched;t.ambient->mate_degree=paired?18:0;
   t.ambient->exact_graph=exact;
   t.ambient->local_degrees=local;
   if(argc>12&&string(argv[12])!="each")t.ambient->marked_mate=stoul(argv[12]);
   t.ambient->baseline&=t.ambient->trace(((1u<<13)-1)^((1u<<outer)-1),0);
   if(twins){array<int,7> map=three?array<int,7>{13,11,14,12,15,16,0}:array<int,7>{13,14,15,10,11,12,16};vector<Mask> T;
    vector<unsigned> words=three?vector<unsigned>{53u,58u,60u}:vector<unsigned>{71u,75u,116u,120u};
    for(unsigned z:words){Mask x=0;for(int i=0;i<7;i++)if(z>>i&1)x|=1u<<map[i];T.push_back(x);}
    if(T[0]!=(15u<<13))return 9;
    for(Mask x:T)t.ambient->baseline&=~t.ambient->trace(x,0);
    for(size_t i=0;i<T.size();i++)for(size_t j=0;j<i;j++)t.ambient->baseline&=~t.ambient->trace(T[i]|T[j],T[i]&T[j]);
   }
  }
  if(argc>12&&string(argv[12])=="each"){
   if(!paired)return 7;set<Mask> todo(t.Y.begin(),t.Y.end());for(Mask z:F)todo.insert(z|(1u<<17));
   while(!todo.empty()){
    Mask seed=*todo.begin();vector<Mask> orbit{seed};todo.erase(seed);
    for(size_t i=0;i<orbit.size();i++)for(auto [a,b]:t.twin_labels){
     Mask u=t.exchange(orbit[i],a,b);if(todo.erase(u))orbit.push_back(u);}
    t.ambient->marked_mate=seed;t.nodes=0;t.witness.clear();t.solve();
    cout<<m<<' '<<seed<<' '<<orbit.size()<<' '<<t.nodes<<' '<<(t.nodes>limit)<<' '<<t.witness.size()<<endl;
   }
   continue;
  }
  if(!t.price||!t.price->impossible(F,{},outer,t.center_cap))t.solve();
  cout<<m<<' '<<t.n<<' '<<t.nodes<<' '<<(t.nodes>limit)<<' '<<t.witness.size();for(Mask y:t.witness)cout<<' '<<y;cout<<endl;
 }
}
