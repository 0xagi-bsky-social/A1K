// Independent projection onto the entire first link, in batches of target families.
#define main single_replay
#include "../replay.cpp"
#undef main
#include <memory>
struct Family{
    vector<W> pattern;
    unordered_map<W,vector<int>> lookup;
    explicit Family(string name):pattern(filedata<W>("orient_"+name+".txt")){}
    const vector<int>& good(W bad){
        auto [i,fresh]=lookup.try_emplace(bad);if(fresh)
            for(int k=0;k<int(pattern.size());k++)if(!(pattern[k]&bad))i->second.push_back(k);
        return i->second;
    }
};
struct Variant{
    int a,b,maxsum=0;
    Family &first,second;vector<int>sums,active;long long eligible=0;
    Variant(int a,int b,Family&l,string n):a(a),b(b),first(l),second(n),sums(l.pattern.size()*second.pattern.size()){}
    void score(const vector<int>& l,W bad2,W charge1,W charge2,int cap){
        if(l.empty())return;const auto&r=second.good(bad2);if(r.empty())return;eligible++;
        int width=second.pattern.size();
        for(int i:l){int upper=cap-popcount(charge1&first.pattern[i]);if(upper<=0)continue;
            for(int j:r){int val=upper-popcount(charge2&second.pattern[j]);if(val<=0)continue;
                int id=i*width+j;if(!sums[id])active.push_back(id);sums[id]+=val;
            }
        }
    }
    void done(){for(int i:active){maxsum=max(maxsum,sums[i]);sums[i]=0;}active.clear();}
    void report(int n,long long traces){
        ofstream out("multiverify_"+to_string(a)+"_"+to_string(b)+".log");
        out<<a<<' '<<b<<' '<<n<<' '<<(long long)n*sums.size()<<' '<<traces<<' '<<eligible<<' '<<maxsum<<endl;
    }
};
void geometry(Side& side,const vector<int>& board,const vector<unsigned char>& equality,const vector<M>& ts,const vector<int>& index,int stride){
    side.triples.clear();side.incident.fill(0);M pivot=(1u<<side.pbits)-1;
    for(int x=0;x<side.n;x++)for(int y=x+1;y<side.n;y++)for(int z=y+1;z<side.n;z++){
        M face=(1u<<board[x])|(1u<<board[y])|(1u<<board[z]);W j=W(1)<<side.triples.size();side.triples.push_back(face);
        for(int i:{x,y,z})side.incident[board[i]]|=j;
    }
    for(M t:ts){
        W active=0;for(int j=0;j<int(side.triples.size());j++)if(equality[size_t(t)*stride+index[side.triples[j]&pivot]])active|=W(1)<<j;
        side.tables[t]=active;
    }
}
// The equality tables depend only on the ordered projections of board labels into
// the fixed support. Fresh-site identities still enter each trace through incident[].
struct WorkspaceCache {
    unordered_map<W,vector<W>> data;
    const vector<W>& fill(Side& side,const vector<int>& board,const vector<unsigned char>& eq,const vector<M>& ts,const vector<int>& bi,int stride){
        M pivot=(1u<<side.pbits)-1;W key=0;
        assert(side.pbits<=15);
        for(int i:board)key=16*key+(i<side.pbits?i+1:0);
        side.triples.clear();side.incident.fill(0);
        for(int x=0;x<side.n;x++)for(int y=x+1;y<side.n;y++)for(int z=y+1;z<side.n;z++){
            auto face=(1u<<board[x])|(1u<<board[y])|(1u<<board[z]);W idx=W(1)<<side.triples.size();side.triples.push_back(face);
            for(int i:{x,y,z})side.incident[board[i]]|=idx;
        }
        auto [it,fresh]=data.try_emplace(key);
        if(fresh){
            auto& result=it->second;result.reserve(ts.size());
            for(M t:ts){
                W w=0;for(int i=0;i<int(side.triples.size());i++)if(eq[size_t(t)*stride+bi[side.triples[i]&pivot]])w|=W(1)<<i;
                result.push_back(w);
            }
        }
        return it->second;
    }
};
#ifndef OMIT_BATCH_ENTRY
#include "../sixteen17/early_left.hpp"
int main(int argc,char**argv){
    assert(argc>=3&&argc<=5);int k=stoi(argv[1]),w=stoi(argv[2]),sourceDegree=argc>=4?stoi(argv[3]):17;bool screen=argc==5;
    vector<M> first=filedata<M>("first_"+to_string(k)+".txt");M u=0;for(M a:first)u|=a;int p=bit_width(u);assert((1u<<p)-1==u&&int(first.size())==sourceDegree);
    Family f9("9"),f10("10");int mobile=17;ifstream cfg("target_degree.txt");if(cfg)cfg>>mobile;ifstream mf(mobile==17?"../shapes17.txt":"target_shapes.txt");assert(mf);
    vector<unique_ptr<Variant>> vs;int j=0;string lo,hi,nm;
    while(mf>>lo>>hi){
        if((sourceDegree!=17||j>=k)&&(hi=="q"||hi.starts_with("seven_")?7:6)==w){vs.emplace_back(new Variant(k,j,lo=="9"?f9:f10,hi));nm=hi;}
        ++j;
    }
    if(vs.empty())return 0;
    vector<M> possible,bs;vector<int> bi(1u<<p,-1),used(1u<<p);
    for(M b=0;b<=u;b++)if(popcount(b)<=3){bi[b]=int(bs.size());bs.push_back(b);}
    int stride=bs.size();vector<unsigned char> eq(size_t(1u<<p)*stride);
    for(M t=0;t<=u;t++)if(popcount(t)<=4){
        possible.push_back(t);for(M a:first)used[t]+=(a&t)==t;
        for(M b:bs)for(M a:first)if((a&b)==(a&t)&&(a&b)==(b&t)){eq[size_t(t)*stride+bi[b]]=1;break;}
    }
    Side L("9",p),R(nm,p); WorkspaceCache lc,rc; vector<int> ti(1u<<p);for(int j=0;j<int(possible.size());j++)ti[possible[j]]=j;
    ifstream boards("boards_"+to_string(k)+"_"+to_string(w)+".txt");assert(boards);int n,idx=0;long long traces=0;
    map<int,unique_ptr<LeftScreen>> screens;
    while(boards>>n){
        vector<int>x(6),y(w);for(auto&i:x)boards>>i;for(auto&i:y)boards>>i;
        const auto& lt=lc.fill(L,x,eq,possible,bi,stride);const auto& rt=rc.fill(R,y,eq,possible,bi,stride);
        auto score=[&](M t,W hits_left,W hits_right,int size){
            ++traces;M inside=t&u;W ba=lt[ti[inside]]&~hits_left,bb=rt[ti[inside]]&~hits_right;
            const auto& v9=f9.good(ba);if(v9.empty())return;const auto& v10=f10.good(ba);
            int cap=size==0?1000:size==1?20:size==2?6:size==3?2:1;
            if(size&&size<4&&t==inside)cap-=used[inside];
            W c1=0,c2=0;if(size&&size<4){
                for(int i=0;i<int(L.triples.size());i++)if((t&L.triples[i])==t)c1|=W(1)<<i;
                for(int i=0;i<int(R.triples.size());i++)if((t&R.triples[i])==t)c2|=W(1)<<i;
            }
            for(auto&v:vs){
                const auto& opts=&v->first==&f9?v9:v10;
                if(!size && !opts.empty() && !v->second.good(bb).empty()){cerr<<"empty trace"<<endl;abort();}
                v->score(opts,bb,c1,c2,cap);
            }
        };
        if(screen){
            if(!screens[n])screens[n]=make_unique<LeftScreen>(n,first);
            auto& state=*screens[n];const auto& selected=state.candidates(L.triples,f10.pattern);
            traces+=state.traces.size()-selected.size();
            for(M t:selected){W ax=0,bx=0;for(M extras=t&~u;extras;extras&=extras-1){int h=countr_zero(extras);ax|=L.incident[h];bx|=R.incident[h];}score(t,ax,bx,popcount(t));}
        }else for(M t:possible){
            int size=popcount(t);
            auto walk=[&](auto&& self,int next,M extra,W l,W r,int m)->void{
                score(t|extra,l,r,size+m);if(size+m==4)return;
                for(int v=next;v<n;v++)self(self,v+1,extra|(1u<<v),l|L.incident[v],r|R.incident[v],m+1);
            };
            walk(walk,p,0,0,0,0);
        }
        for(auto&v:vs)v->done();idx++;
    }
    for(auto&v:vs)v->report(idx,traces);
}

#endif
