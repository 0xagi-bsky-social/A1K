// Project the exact four-set incidence cells at a seven-point onto the three
// neighbor degrees. Keep the full three marked tags and reuse a grade consistently.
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
#include <unordered_set>
#include <vector>
using namespace std;using V=vector<int>;using Key=array<int,3>;using Mask=uint64_t;
int sig(const V& K,int v){V edges,parts;for(int r:K)if(r>>v&1)edges.push_back(r^(1<<v));while(edges.size()){int m=edges.back(),n=1;edges.pop_back();for(;;){auto j=find_if(edges.begin(),edges.end(),[&](int t){return bool(m&t);});if(j==edges.end())break;m|=*j;edges.erase(j);n++;}parts.push_back(8*popcount(unsigned(m))+n);}sort(parts.begin(),parts.end());int val=0;for(int p:parts)val=64*val+p;return val;}
int main(int argc,char**argv){assert(argc==5);ifstream links(argv[1]),cells(argv[2],ios::binary),known(argv[3]);ofstream out(argv[4]);assert(links&&cells&&known&&out);set<int> admitted;int id;while(known>>id)admitted.insert(id);
    map<Key,set<Key>> rows;array<unsigned char,16>c;unsigned nrow=0;
    while(cells.read((char*)c.data(),16)){
        if(c[0]>19)continue;array<int,4>d{};for(int m=0;m<16;m++)for(int i=0;i<4;i++)if(m>>i&1)d[i]+=c[m];
        if(*min_element(d.begin(),d.end())!=7||count(d.begin(),d.end(),16)>1)continue;
        int l=find(d.begin(),d.end(),7)-d.begin();bool good=true;
        for(int i=0;i<4;i++){
            int corner=2*c[0];for(int j=0;j<4;j++)if(j!=i){corner+=c[1<<j];int co=0;for(int m=0;m<16;m++)if((m>>i&1)&&(m>>j&1))co+=c[m];good&=d[i]+d[j]>=max(19,16+co);}good&=corner<=59;
        }if(!good)continue;++nrow;Key satellites;int t=0;for(int j=0;j<4;j++)if(j!=l)satellites[t++]=j;
        do {Key tags{},grades{};for(int j=0;j<3;j++){int q=satellites[j];tags[j]=c[(1<<l)|(1<<q)]+4*c[15^(1<<q)];grades[j]=d[q];}rows[tags].insert(grades);}while(next_permutation(satellites.begin(),satellites.end()));
    }
    cout<<"raw permitted seven rows "<<nrow<<" marked signatures "<<rows.size()<<endl;
    int k=0;string line;while(getline(links,line)){
        istringstream f(line);int d;f>>d;if(d!=7)continue;int id=k++;if(!admitted.count(id))continue;V K(7);for(int& r:K)f>>r;
        vector<pair<Mask,vector<Mask>>> options;int support=0;
        for(int e:K){Key tags{},v{};int i=0;Mask digits=0;for(int b=e;b;b&=b-1){int a=b&-b;v[i]=countr_zero(unsigned(a));digits|=Mask(7)<<(3*v[i]);for(int z:K)if(z!=e){tags[i]+=(z&e)==a;tags[i]+=4*((z&e)==(e^a));}i++;}vector<Mask> choices;for(auto& g:rows[tags]){Mask word=0;for(int j=0;j<3;j++){assert(12<=g[j]&&g[j]<=16);word|=Mask(g[j]-11)<<(3*v[j]);}choices.push_back(word);}options.emplace_back(digits,choices);support|=e;}
        sort(options.begin(),options.end(),[](auto& u,auto& v){return u.second.size()<v.second.size();});
        int span=popcount(unsigned(support));Mask assigned=0;unordered_set<Mask> states{0};
        for(auto& [bits,choices]:options){unordered_set<Mask> next;Mask common=bits&assigned;for(Mask st:states)for(Mask z:choices){if((st^z)&common)continue;Mask now=st|z;
            int n16=0,sum=0,marked=0;for(int b=support;b;b&=b-1){unsigned v=countr_zero(unsigned(b)),x=(now>>(3*v))&7;n16+=x==5;if(x){marked++;sum+=11+x;}}
            int free=17-span;if(n16>1||sum+12*(span-marked)+7*free>213||sum+15*(span-marked)+15*free+(1-n16)<213)continue;next.insert(now);
        }states.swap(next);assigned|=bits;if(states.empty())break;}
        set<V> profiles;for(Mask st:states){V profile(6);int total=0;for(int b=support;b;b&=b-1){int i=countr_zero(unsigned(b)),g=(st>>(3*i))&7;assert(1<=g&&g<=5);profile[g-1]++;total+=11+g;if(g==5)profile[5]=sig(K,i);}int free=17-span,missing=1-profile[4];if(free<missing||total+7*free+9*missing>213||total+15*free+missing<213)continue;profiles.insert(profile);}
        cout<<"link "<<id<<" span "<<span<<" marked assignments "<<states.size()<<" neighbor profiles "<<profiles.size()<<endl;
        for(auto& z:profiles){out<<id;for(int v:z)out<<' '<<v;out<<'\n';}
    }
}
