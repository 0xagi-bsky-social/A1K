from pathlib import Path
p=Path(__file__).resolve().parent
s=(p/'seven_degrees.cpp').read_text().replace('int main(int argc', '''int tagword(int d,Key a){sort(a.begin(),a.end());return ((8*d+a[0])*8+a[1])*8+a[2];}
using Ports=array<int,7>;
int main(int argc''').replace('assert(argc==5);','assert(argc==6);')
s=s.replace('    map<Key,set<Key>> rows;', '''    map<int,set<Ports>> pool;ifstream dom(argv[5]);assert(dom);map<V,int> dmark;int d0,mark0;while(dom>>d0>>mark0){V es(d0);for(int& e:es)dom>>e;dmark[es]=mark0;}
    int rank=0;string line;set<int> admitted16{11,17,20,21,23,24,31,32,33,34,35};while(getline(links,line)){
        istringstream f(line);int d;f>>d;if(d<12||d>16)continue;V K(d);int used=0;for(int& e:K){f>>e;used|=e;}if(d==16){if(!admitted16.count(rank++))continue;}else{V es=K;sort(es.begin(),es.end());if(!dmark.at(es))continue;}
        array<V,17> tokens;for(int e:K){Key A{},sites{};int i=0;for(int bits=e;bits;bits&=bits-1){int a=bits&-bits;sites[i]=countr_zero(unsigned(a));for(int r:K)if(r!=e){A[i]+=(r&e)==a;A[i]+=4*((r&e)==(e^a));}i++;}
            for(i=0;i<3;i++)tokens[sites[i]].push_back(8*tagword(d,A)+A[i]);}
        for(int b=used;b;b&=b-1){int j=countr_zero(unsigned(b)),type=sig(K,j);auto& word=tokens[j];assert(word.size()<=6);for(int subset=1;subset<(1<<word.size());subset++){
            Ports port{};int n=0;for(int a=0;a<int(word.size());a++)if(subset>>a&1)port[n++]=word[a];sort(port.begin(),port.begin()+n);pool[type].insert(port);
        }}
    }links.clear();links.seekg(0);
    map<Key,set<Key>> rows;''')
a=s.index('do {Key tags{},grades{};');b=s.index('while(next_permutation(satellites',a)
s=s[:a]+'''do {Key tags{},ports{};for(int j=0;j<3;j++){int q=satellites[j];tags[j]=c[(1<<l)|(1<<q)]+4*c[15^(1<<q)];Key a{};int n=0;for(int h=0;h<4;h++)if(h!=q)a[n++]=c[(1<<q)|(1<<h)]+4*c[15^(1<<h)];
            int towardlow=c[(1<<l)|(1<<q)]+4*c[15^(1<<l)];ports[j]=8*tagword(d[q],a)+towardlow;
        }rows[tags].insert(ports);}'''+s[b:]
s=s.replace('int k=0;string line;','int k=0;')
a=s.index('        vector<pair<Mask,vector<Mask>>>');b=s.index('        for(auto& z:profiles)',a)
s=s[:a]+'''        struct Options{Key v;vector<Key> configs;};vector<Options> choices;int support=0;
        for(int e:K){Key tags{},v{};int i=0;for(int b=e;b;b&=b-1){int a=b&-b;v[i]=countr_zero(unsigned(a));for(int z:K)if(z!=e){tags[i]+=(z&e)==a;tags[i]+=4*((z&e)==(e^a));}i++;}
            auto& o=choices.emplace_back();o.v=v;for(auto& z:rows[tags]){bool good=true;for(int j=0;j<3;j++){Ports singleton{};singleton[0]=z[j];good&=pool[sig(K,v[j])].count(singleton);}if(good)o.configs.push_back(z);}support|=e;}
        sort(choices.begin(),choices.end(),[](auto& u,auto& v){return u.configs.size()<v.configs.size();});
        array<Ports,17> state{};array<int,17> degree{},nslot{},types{};for(int j=0;j<17;j++)types[j]=sig(K,j);
        set<V> profiles;uint64_t nodes=0,hits=0;int span=popcount(unsigned(support));
        auto walk=[&](auto self,int step,int sum,int n16,int nused)->void{
            nodes++;int outside=17-span,free=span-nused,missing=1-n16;
            if(missing<0||sum+12*free+7*outside>213||sum+15*(free+outside)+missing<213)return;
            if(step==7){if(outside<missing||sum+7*outside+9*missing>213)return;++hits;V h(6);for(int j=0;j<17;j++)if(degree[j]){h[degree[j]-12]++;if(degree[j]==16)h[5]=types[j];}profiles.insert(h);return;}
            auto& row=choices[step];for(auto& z:row.configs){int add=0,add16=0,m=0,ix=0;array<Ports,3> saved{};for(;ix<3;ix++){
                int j=row.v[ix],d=z[ix]/4096;assert(d>=12&&d<=16);if(degree[j]&&degree[j]!=d)break;Ports tmp=state[j];tmp[nslot[j]]=z[ix];sort(tmp.begin(),tmp.begin()+nslot[j]+1);if(!pool[types[j]].count(tmp))break;
                if(!degree[j]){degree[j]=d;add+=d;add16+=d==16;m++;}saved[ix]=state[j];state[j]=tmp;nslot[j]++;}
                if(ix==3)self(self,step+1,sum+add,n16+add16,nused+m);
                while(ix--){int j=row.v[ix];state[j]=saved[ix];if(!--nslot[j])degree[j]=0;}
            }
        };walk(walk,0,0,0,0);cout<<"link "<<id<<" span "<<span<<" nodes "<<nodes<<" marked assignments "<<hits<<" neighbor profiles "<<profiles.size()<<endl;
'''+s[b:]
(p/'seven_reciprocal.cpp').write_text(s)
