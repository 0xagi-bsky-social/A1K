// Independent complete projection onto the whole fixed link and exact integer certificate replay.
#define OMIT_BATCH_ENTRY
#include "../nonadjacent17/multi_replay.cpp"
#include <sstream>
#include <set>
struct Record{int primary=0,claim=-1,degree=0;vector<int> prices;vector<M> traces;};
struct BoardRecord{map<pair<int,int>,Record>cases;};
using Numbers=vector<int>;
vector<M> restore(const Side&s,int i){
    vector<M> rows;
    for(W z=s.patterns[i];z;z&=z-1)rows.push_back(s.triples[countr_zero(z)]);
    return rows;
}
M anchor(int x){return M(1)<<x;}
void verify(const Record& rec,const vector<M>& force,int n,int goal){
    vector<M> traces;vector<int> caps;auto sorted=rec.traces;sort(sorted.begin(),sorted.end());
    for(M t:sorted){
        int k=popcount(t);int cap=k==4?1:k==3?2:k==2?6:rec.degree;
        if(k<4)for(M s:force)cap-=((s&t)==t);
        if(cap>0){traces.push_back(t);caps.push_back(cap);}
    }
    int cost=0,d=force.size(),m=traces.size();vector<char> covered(m);
    auto sitecut=[&](M s,int cap){
        for(M v:force)cap-=((s&v)==s);cost+=cap;
        for(int j=0;j<m;j++)if((traces[j]&s)==s)covered[j]=1;
    };
    for(int code:rec.prices){
        if(code>=1000000000){
            M s=code-1000000000;assert(rec.degree==16&&(popcount(s)==2||popcount(s)==3));sitecut(s,popcount(s)==2?6:2);
        }else if(code>=d){
            assert(code<d+n);sitecut(anchor(code-d),rec.degree);
        }else if(code>=0){
            M r=force[code];cost+=20;for(M f:force)cost-=!(f&r);
            for(int j=0;j<m;j++)if(!(r&traces[j]))covered[j]=1;
        }else{
            assert(rec.degree==16);int origin=(-code-1)/2,rev=(-code-1)%2;int z=d+m;assert(origin<z);
            vector<M> words=force;words.insert(words.end(),traces.begin(),traces.end());
            vector<int> chosen{origin};
            for(int k=0;k<z;k++){
                int a=rev?z-k-1:k;if(a==origin)continue;
                bool ok=true;for(int b:chosen)if(!(words[a]&words[b])){
                    if(a<d||b<d){ok=false;break;}
                    bool ref=false;for(M f:force)if(!(f&(words[a]|words[b]))){ref=true;break;}
                    if(!ref){ok=false;break;}
                }
                if(ok)chosen.push_back(a);
            }
            cost+=20;for(int i:chosen)if(i<d)cost--;else covered[i-d]=1;
        }
    }
    for(int i=0;i<m;i++)if(!covered[i])cost+=caps[i];
    assert(cost==rec.claim&&cost<goal);
}
int main(int argc,char**argv){
    assert(argc==5);string dir=string(argv[1])+"/";vector<M> fixed=filedata<M>(dir+"fixed"),common=filedata<M>(dir+"shared");
    int target=17;ifstream config("../target_degree.txt");if(config)config>>target;int total=16+target,k=common.size(),goal=55-total+k;assert(fixed.size()+k==16);
    M u=0;for(M v:fixed)u|=v;for(M v:common)u|=v;int p=bit_width(u);assert(u==(1u<<p)-1);
    vector<BoardRecord> raw;ifstream src(dir+"results.log");string line;int expected=-1;
    while(getline(src,line)){
        string tag;istringstream str(line);str>>tag;
        if(tag=="open"){int b,i,j,sum;str>>b>>i>>j>>sum;if(int(raw.size())<=b)raw.resize(b+1);raw[b].cases[{i,j}].primary=sum;}
        else if(tag=="summary"){while(str>>tag){}expected=stoi(tag);}
    }
    assert(expected>=0);
    auto claims=[&](string file,int degree){
        ifstream in(dir+file);assert(in);
        while(getline(in,line)){istringstream st(line);int b,i,j,z;st>>b>>i>>j>>z;auto &r=raw.at(b).cases.at({i,j});
        assert(!r.degree&&r.primary>=55);r.claim=z;r.degree=degree;while(st>>z)r.prices.push_back(z);}
    };
    claims("sieve.txt",18);claims("strong_sieve.txt",16);
    set<tuple<int,int,int>> rational;ifstream rem(dir+"strong_hard.txt");assert(rem);int b,i,j,pv;
    while(rem>>b>>i>>j>>pv){assert(raw.at(b).cases.at({i,j}).primary==pv);rational.insert({b,i,j});}
    vector<M> possible,bs;vector<int> bi(1u<<p,-1),used(1u<<p);
    for(M b=0;b<=u;b++)if(popcount(b)<=3){bi[b]=bs.size();bs.push_back(b);}
    int stride=bs.size();vector<unsigned char> eq(size_t(1u<<p)*stride);
    for(M t=0;t<=u;t++)if(popcount(t)<=4){
        possible.push_back(t);for(M a:fixed)used[t]+=(a&t)==t;for(M a:common)used[t]+=(a&t)==t;
        for(M b:bs)for(M a:fixed)if((a&t)==(b&t)&&(a&t)==(b&a)){eq[size_t(t)*stride+bi[b]]=1;break;}
    }
    Side L(dir+"near",p,stoi(argv[3])),R("../orient_"+string(argv[2])+".txt",p,stoi(argv[4]));
    ifstream boards(dir+"boards");assert(boards);int n,bid=0,width=R.patterns.size(),height=L.patterns.size(),checked=0,prices=0,maximum=0;
    long long layouts=0;
    while(boards>>n){
        assert(n<26);vector<int>x(L.n),y(R.n);for(auto& a:x)boards>>a;for(auto& a:y)boards>>a;
        geometry(L,x,eq,possible,bi,stride);geometry(R,y,eq,possible,bi,stride);
        vector<int> sums(width*height);vector<Record*> records(sums.size());
        if(bid<int(raw.size()))for(auto& [pair,r]:raw[bid].cases)records[pair.first*width+pair.second]=&r;
        auto score=[&](M t,W lx,W rx,int sz){
            M inside=t&u;const auto& ls=L.options(inside,lx);if(ls.empty())return;const auto& rs=R.options(inside,rx);if(rs.empty())return;
            assert(t);int d=sz==4?1:sz==3?2:sz==2?6:20;
            if(sz<4&&inside==t)d-=used[t];
            if(d<=0)return;
            W h1=0,h2=0;if(sz<4){for(int k=0;k<int(L.triples.size());k++)if((t&L.triples[k])==t)h1|=W(1)<<k;
                for(int k=0;k<int(R.triples.size());k++)if((t&R.triples[k])==t)h2|=W(1)<<k;}
            for(int i:ls){int c=d-popcount(L.patterns[i]&h1);if(c<=0)continue;
                for(int j:rs){int add=c-popcount(R.patterns[j]&h2);if(add<=0)continue;int pos=i*width+j;
                    sums[pos]+=add;if(records[pos])records[pos]->traces.push_back(t);}
            }
        };
        for(M t:possible){
            auto walk=[&](auto&& self,int next,M ext,W lx,W rx,int sz)->void{
                score(t|ext,lx,rx,sz);if(sz==4)return;
                for(int h=next;h<n;h++)self(self,h+1,ext|anchor(h),lx|L.incident[h],rx|R.incident[h],sz+1);
            };
            walk(walk,p,0,0,0,popcount(t));
        }
        for(int pos=0;pos<int(sums.size());pos++){
            int all=total-k+sums[pos];maximum=max(maximum,all);
            if(all<55){assert(!records[pos]);continue;}
            int i=pos/width,j=pos%width;Record* r=records[pos];assert(r&&all==r->primary);checked++;
            if(r->degree){
                vector<M> force;for(M v:fixed)force.push_back(v|anchor(26));
                for(M v:common)force.push_back(v|anchor(26)|anchor(27));
                for(M v:restore(L,i))force.push_back(v|anchor(27));for(M v:restore(R,j))force.push_back(v|anchor(27));
                verify(*r,force,n,goal);prices++;
            }else assert(rational.contains({bid,i,j}));
            r->traces.clear();
        }
        bid++;layouts+=sums.size();
    }
    assert(checked==expected&&prices+int(rational.size())==checked);
    cout<<argv[1]<<" boards "<<bid<<" layouts "<<layouts<<" initial_upper "<<maximum<<" open_reconstructed "<<checked<<" integer_covers "<<prices<<" rational_rows "<<rational.size()<<endl;
}
