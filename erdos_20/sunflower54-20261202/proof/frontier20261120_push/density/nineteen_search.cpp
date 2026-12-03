#include "shore_clique_search.hpp"
int main(int argc,char**argv){
 if(argc<4)return 2;
 auto root=filesystem::absolute(argv[1]).lexically_normal();int k=stoi(argv[2]);long long budget=stoll(argv[3]);
 int b=argc>4?stoi(argv[4]):12,outer=argc>5?stoi(argv[5]):12;
 if(k<7||k>16||b<9||b>outer||outer>12)return 3;
 int lo=argc>6?stoi(argv[6]):0,hi=argc>7?stoi(argv[7]):1000000;
 ifstream capfile(root/"nineteen_link_caps.txt");
 const bool low14=argc>8&&string(argv[8])=="flow14";
 const bool flow=low14||(argc>8&&string(argv[8])=="flow");
 const bool prop=flow||(argc>8&&(string(argv[8])=="prop"||string(argv[8])=="propprice"));
 const bool fibre=prop||(argc>8&&(string(argv[8])=="fibre"||string(argv[8])=="fibreprice"));
 const bool priced=flow||(argc>8&&(string(argv[8])=="price"||string(argv[8])=="fibreprice"||string(argv[8])=="propprice"));
 const bool joint=fibre||priced||(argc>8 && string(argv[8])=="joint");
 const bool capped=joint||(argc>8 && string(argv[8])=="cap");map<int,int> cap;
 if(capped){int h,i,v;while(capfile>>h>>i>>v)if(h==k)cap[i]=v;if(cap.empty())return 4;}
 set<int> only;if(argc>9){ifstream f(argv[9]);int i;while(f>>i)only.insert(i);if(only.empty())return 5;}
 vector<Mask> outside;
 for(Mask a=0;a<(1u<<17);a++)if(popcount(a)==4)outside.push_back(a);
 ifstream file(k<=9?root/("all_low_"+to_string(k)+".txt"):root.parent_path()/"stars"/("eligible_"+to_string(k)+".txt"));
 if(!file)return 6;
 std::set<int> allowed_peak;
 if(argc>10){std::ifstream in(argv[10]);int n;while(in>>n)allowed_peak.insert(n);if(allowed_peak.empty())return 8;}
 std::unique_ptr<NineteenCaps> caps;
 if(joint)caps=std::make_unique<NineteenCaps>(root,k,allowed_peak.empty()?nullptr:&allowed_peak);
 std::unique_ptr<ShoreSignaturePrice> prices;
 if(priced)prices=std::make_unique<ShoreSignaturePrice>(root,k,outer,caps->complete,caps->minimum,2280,170,76);
 int i=-1;string l;
 while(getline(file,l)){
  ++i;if(i<lo||i>=hi||(!only.empty()&&!only.count(i)))continue;
  stringstream ss(l);vector<Mask> K;Mask x;while(ss>>x)K.push_back(x);
  if(bit_width(*max_element(K.begin(),K.end()))>b)continue;
  if(k==9&&all_of(K.begin(),K.end(),[&](Mask a){return all_of(K.begin(),K.end(),[&](Mask b){return bool(a&b);});}))continue;
  Test test(K,budget,b,19);test.outer_board=outer;
  int max_ambient=std::min(low14?14:16,capped?cap.at(i):16);
  NineteenEnvironment domain(outside,K,15u<<13,max_ambient,outer);domain.ground_cap=low14?14:16;
  domain.flow=flow;domain.propagate=prop;domain.root_fibres=fibre;domain.local_caps=caps.get();domain.prices=prices.get();test.nineteen=&domain;test.interior_only=argc>8&&string(argv[8])=="interior";test.fast=true;test.deep=true;test.support_floor=argc>11?stoi(argv[11]):11;
  test.prepare_twins();if(!priced||!prices->impossible(K,{},outer,max_ambient))test.solve();
  cout<<i<<' '<<test.n<<' '<<test.nodes<<' '<<(test.nodes>budget)<<' '<<test.witness.size();
  for(Mask y:test.witness)cout<<' '<<y;cout<<endl;
 }
}
