// Project the three or six complete high links onto one half of the degree-six star.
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
#include <unordered_map>
#include <vector>
using namespace std;
using Q=vector<pair<int,int>>;
using K=vector<int>;
using P=array<unsigned char,32>;
using Rec=array<int,6>;
constexpr int low=6;
const K half{21,38,56};
struct Role{int d;Q words;bool operator<(Role const& a)const{return tie(d,words)<tie(a.d,a.words);}};
struct Mark{vector<int> k;int at;};
map<Role,vector<Mark>> src;
map<P,int> signatures;
map<pair<int,Role>,vector<Rec>> db;
int V;vector<P> inverse(1);
vector<int> bits(int m){vector<int> a;for(;m;m&=m-1)a.push_back(countr_zero(unsigned(m)));return a;}
int main(int argc,char**argv){assert(argc==6);V=stoi(argv[1]);int leaf=1;ifstream tokens(argv[2]),full(argv[3]),sigs(argv[4]);assert(tokens&&full&&sigs);
    map<array<int,4>,int> tok;int idx=0;array<int,4> line;while(tokens>>line[0]>>line[1]>>line[2]>>line[3])tok[line]=idx++;
    for(string l;getline(full,l);){istringstream in(l);int d;in>>d;if(d<14||d>15)continue;vector<int> k(d);int span=0;
        for(int& r:k){in>>r;span=max(span,int(bit_width(unsigned(r))));}if(span>=V)continue;
        vector<Q> marks(span);for(int r:k){auto s=bits(r);array<int,4> tags;tags[0]=d;
            for(int j=0;j<3;j++){int b=1<<s[j],tag=0;for(int f:k)if(r!=f)tag+=int((f&r)==b)+4*int((f&r)==(r^b));tags[j+1]=tag;}
            auto sorted=tags;sort(sorted.begin()+1,sorted.end());int t=tok.at(sorted);for(int j=0;j<3;j++)marks[s[j]].emplace_back(t,tags[j+1]);}
        for(int j=0;j<span;j++)if(marks[j].size()<=2){sort(marks[j].begin(),marks[j].end());src[{d,marks[j]}].push_back({k,j});}
    }
    auto rows=[&](int center,Role role)->const vector<Rec>&{
        auto key=make_pair(center,role);if(db.count(key))return db.at(key);
        vector<int> targets;for(int r:half)if(r>>center&1)targets.push_back(r^(1<<center));
        set<Rec> records;
        for(auto const& based:src[role]){
            auto& k=based.k;int x=based.at;vector<int> actual;for(int a:k)if(a>>x&1)actual.push_back(a^(1<<x));sort(actual.begin(),actual.end());
            assert(actual.size()==targets.size());do{
                for(int orientations=0;orientations<(1<<actual.size());orientations++){
                    array<int,7> coord;coord.fill(-1);coord[low]=x;int chosen=1<<x;bool ok=true;
                    for(int h=0;h<int(targets.size());h++){auto a=bits(targets[h]),b=bits(actual[h]);assert(a.size()==2&&b.size()==2);
                        for(int j=0;j<2;j++){int q=b[j^(orientations>>h&1)];if(chosen>>q&1){ok=false;break;}chosen|=1<<q;coord[a[j]]=q;}}
                    if(!ok)continue;
                    auto embed=[&](auto&& self,int pos,int occupied)->void{
                        if(pos==6){array<P,6> data{};Rec r{};array<int,17> label{};
                            for(int u=0;u<7;u++)if(u!=center)label[coord[u]]=1<<u;
                            for(int a:k){int mask=1<<center;for(int b=a;b;b&=b-1)mask|=label[countr_zero(unsigned(b))];
                                for(int j=0;j<6;j++)if(j!=center&&(mask>>j&1)){
                                    int other=mask&~((1<<j)|(1<<center)),code=0,unit=1;
                                    for(int p=0;p<7;p++)if(p!=j&&p!=center){if(other>>p&1)code+=unit;unit*=2;}
                                    ++data[j][code];
                                }}
                            for(int j=0;j<6;j++)if(j!=center){auto [it,add]=signatures.emplace(data[j],signatures.size()+1);if(add)inverse.push_back(data[j]); r[j]=it->second;}
                            records.insert(r);return;
                        }
                        if(pos==center||coord[pos]>=0){self(self,pos+1,occupied);return;}
                        // Unused exterior coordinates are interchangeable even after previously embedding others.
                        int span=0;for(int a:k)span=max(span,int(bit_width(unsigned(a))));bool usedExtra=false;
                        for(int j=0;j<V-1;j++)if(!(occupied>>j&1)){if(j>=span&&usedExtra)continue;if(j>=span)usedExtra=true;
                            coord[pos]=j;self(self,pos+1,occupied|(1<<j));coord[pos]=-1;}
                    };embed(embed,0,chosen);
                }
            }while(next_permutation(actual.begin(),actual.end()));
        }
        return db.emplace(key,vector<Rec>(records.begin(),records.end())).first->second;
    };
    int id,alive=0;while(sigs>>id){array<Role,6> role;for(auto& q:role){int n;sigs>>q.d>>n;for(int j=0;j<n;j++){int a,b;sigs>>a>>b;q.words.emplace_back(a,b);}}
        array<vector<Rec>,6> options;vector<int> sites=leaf?vector<int>{2,4,5,0,1,3}:vector<int>{2,4,5};
        for(int v:sites)options[v]=rows(v,role[v]);
        bool changed=true;while(changed){changed=false;for(int u:sites)for(int v:sites)if(u!=v){
            set<int> present;for(auto& r:options[v])present.insert(r[u]);
            auto& o=options[u];auto end=remove_if(o.begin(),o.end(),[&](const Rec& a){return !present.count(a[v]);});
            if(end!=o.end()){o.erase(end,o.end());changed=true;}}
        }
        array<Rec,6> chosen;set<array<unsigned char,64>> spectra;long long visits=0;
        auto save=[&](){
            ++visits;array<int,64> profile{};int degreeSum=0;
            for(int mask=0;mask<64;mask++)if(popcount(unsigned(mask))>=2){
                auto pts=bits(mask);int u=pts[0],v=pts[1],co=0,unit=1;
                for(int j=0;j<7;j++)if(j!=u&&j!=v){if(mask>>j&1)co+=unit;unit*=2;}
                profile[mask]=inverse[chosen[u][v]][co];
            }
            for(int j=0;j<6;j++){
                int d=role[j].d;for(int r:half)if(r>>j&1)d--;
                for(int mask=0;mask<64;mask++)if(popcount(unsigned(mask))>=2&&(mask>>j&1))d-=profile[mask];
                if(d<0)return;profile[1<<j]=d;
            }
            int total=49;for(int j=1;j<64;j++)total-=profile[j];if(total<0)return;profile[0]=total;
            vector<int> literal;for(int a:half)literal.push_back(a|64);
            for(int m=0;m<64;m++)if(profile[m]&&popcount(unsigned(m))==4){if(profile[m]!=1)return;literal.push_back(m);}
            for(int i=0;i<int(literal.size());i++)for(int j=0;j<i;j++){
                int a=literal[i],b=literal[j];for(int m=0;m<64;m++)if(profile[m]&&m!=a&&m!=b)
                    if((m&a)==(a&b)&&(m&b)==(a&b))return;
                for(int m:literal)if(m!=a&&m!=b&&(m&a)==(a&b)&&(m&b)==(a&b))return;
            }
            array<unsigned char,64> result;for(int j=0;j<64;j++)result[j]=profile[j];spectra.insert(result);
        };bool witness=false;long long nodes=0;
        auto search=[&](auto&& self,vector<int> rem)->void{
            if(rem.empty()){save();return;}++nodes;
            vector<int> valid;int which=-1;
            for(int v:rem){
                vector<int> choices;
                for(int i=0;i<int(options[v].size());i++){bool ok=true;
                    for(int j:sites)if(find(rem.begin(),rem.end(),j)==rem.end()&&chosen[j][v]!=options[v][i][j]){ok=false;break;}
                    if(ok)choices.push_back(i);}
                if(choices.empty())return;if(which<0||choices.size()<valid.size()){which=v;valid=move(choices);}
            }
            rem.erase(find(rem.begin(),rem.end(),which));for(int i:valid){chosen[which]=options[which][i];self(self,rem);}
        };search(search,sites);alive+=!spectra.empty();
        ofstream out(string(argv[5])+"_"+to_string(V)+"_"+to_string(id)+".txt");
        for(auto const& profile:spectra){for(int s:profile)out<<s<<' ';out<<'\n';}
        cout<<"projection "<<id<<" complete overlaps "<<visits<<" distinct valid "<<spectra.size()<<endl;
        cout<<id<<" compatible "<<witness<<" nodes "<<nodes<<" domains";for(int v:sites)cout<<" "<<options[v].size();cout<<endl;
    }cout<<"total surviving halves "<<alive<<" on "<<V<<" sites"<<endl;
}
