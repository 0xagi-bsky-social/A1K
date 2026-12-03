// Color all sites in one degree class. Match a complete marked pair graph from both ends.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using V=vector<int>;
vector<pair<bool,V>> components(const V& edges,int y){
    array<V,18> adj;int used=0;
    for(int f:edges)if(f>>y&1){unsigned e=f^(1<<y);int a=countr_zero(e),b=bit_width(e)-1;adj[a].push_back(b);adj[b].push_back(a);used|=e;}
    vector<pair<bool,V>> out;
    while(used){int q=used&-used,m=q;
        while(q){int f=q&-q;q^=f;for(int z:adj[countr_zero(unsigned(f))])if(!(m>>z&1)){q|=1<<z;m|=1<<z;}}
        int a=countr_zero(unsigned(m));bool cycle=true;
        for(int b=m;b;b&=b-1){int z=countr_zero(unsigned(b));if(adj[z].size()==1){a=z;cycle=false;}assert(adj[z].size()<3);}
        V parts;int last=-1,cur=a;
        do{parts.push_back(cur);int next=-1;for(int z:adj[cur])if(z!=last){next=z;break;}last=cur;cur=next;}while(cur>=0&&cur!=a);
        used^=m;out.push_back({cycle,parts});
    }return out;
}
int colored_graph(const vector<pair<bool,V>>& comps,int mask){
    V g;for(const auto& [cy,vs]:comps){
        int best=9999,n=vs.size();assert(n<=6);
        for(int k=0;k<(cy?n:1);k++)for(int rev:{0,1}){int word=1;
            for(int j=0;j<n;j++)word=2*word+((mask>>vs[(k+(rev?n-1-j:j))%n])&1);
            best=min(best,word);
        }g.push_back(2*best+int(cy));
    }sort(g.begin(),g.end());assert(g.size()<=2);return g[0]*256+(g.size()>1?g[1]:0);
}
int main(int argc,char**argv){
    assert(argc==8);const int v=stoi(argv[1]),b=stoi(argv[2]),count=stoi(argv[3]);string dir=argv[4];
    ifstream tf(dir+"/tokens.txt"),kf(dir+"/all_links.txt"),lf(argv[5]),rf(argv[6]);ofstream outf(argv[7]);
    assert(tf&&kf&&lf&&rf&&outf);
    map<array<int,4>,int> vocab;vector<int> ds,sc;array<int,4> t;while(tf>>t[0]>>t[1]>>t[2]>>t[3]){
        int rep=0,dbl=0;for(int j=1;j<4;j++){rep+=t[j]/4;dbl+=t[j]%4;}vocab[t]=ds.size();ds.push_back(t[0]);sc.push_back(3*(2*t[0]-1-rep-dbl)-rep);}
    vector<int> allowed(ds.size());while(rf>>t[0]>>t[1]>>t[2]>>t[3]){
        int h=0;for(int x:t)h+=ds[x]==b;for(int x:t)allowed[x]|=1<<h;}
    set<V> signatures;string line;while(getline(lf,line)){istringstream l(line);V z;int a;while(l>>a)z.push_back(a);signatures.insert(z);}
    size_t colored=0,physical=0;set<V>bank;
    for(string ln;getline(kf,ln);){istringstream f(ln);int d,y;f>>d;if(d<9||d>14)continue;
        V K,tokens;unsigned support=0;while(f>>y){K.push_back(y);support|=y;}
        int n=bit_width(support);if(n>=v)continue;int w=0;
        for(int e:K){array<int,4> a{d,0,0,0};int j=1;for(int s=e;s;s&=s-1){int bit=s&-s;
            for(int h:K)a[j]+=((h&e)==bit)+4*((h&e)==(e^bit));j++;}sort(a.begin()+1,a.end());int t=vocab.at(a);tokens.push_back(t);w+=sc[t];}
        V sg=tokens;sort(sg.begin(),sg.end());if(!signatures.contains(sg))continue;++physical;
        vector<vector<pair<bool,V>>> graphs;for(int j=0;j<n;j++)graphs.push_back(components(K,j));
        int root=d==b,need=count-root,free=v-1-n;
        auto color=[&](int mask){
            V sig{d,w};for(int i=0;i<d;i++){
                int c=root+popcount(unsigned(K[i]&mask));if(!(allowed[tokens[i]]>>c&1))return;
                sig.push_back(5*tokens[i]+c+1);}
            ++colored;sort(sig.begin()+2,sig.end());V pairs;
            for(int i=0;i<n;i++)if(((mask>>i)&1)!=root&&!graphs[i].empty()){
                int t=colored_graph(graphs[i],mask);pairs.push_back((root?1:-1)*(t+1));}
            sort(pairs.begin(),pairs.end());sig.insert(sig.end(),pairs.begin(),pairs.end());bank.insert(move(sig));
        };
        auto visit=[&](auto&& self,int from,int mask,int used)->void{
            if(used>=need-free)color(mask);if(used<need)for(int j=from;j<n;j++)self(self,j+1,mask|(1<<j),used+1);
        };visit(visit,0,0,0);
    }
    for(auto& s:bank){for(int z:s)outf<<z<<' ';outf<<'\n';}
    cout<<"physical "<<physical<<" colorings "<<colored<<" distinct "<<bank.size()<<endl;
}
