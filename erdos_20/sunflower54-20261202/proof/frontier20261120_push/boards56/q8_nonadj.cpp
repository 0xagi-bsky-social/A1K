// P10 plus Q8 as the eighteen-link of a second, noncooccurring site.
#define main archived_nineteen_main
#include "../../frontier20261107/research/target56/two_large_roots/nineteen.cpp"
#undef main
#include <cstdint>
using Word=std::uint64_t;
vector<Word> qOrient;int hiExt=0;long long positive=0;
struct Item {Word bad,hit;int net;};
Word marked(U t,const Rows&r,bool owns){Word m=0;for(int j=0;j<(int)r.size();++j){U q=r[j],z=q&t;bool x=owns?z==t:false;if(!owns)for(auto a:pstar)if((a&q)==z&&(a&t)==z){x=true;break;}if(x)m|=Word(1)<<j;}return m;}
void test(const Block&a,const array<int,7>&b){
    ++boards;Rows l=triples(a),r;for(int i=0;i<7;++i)for(int j=i+1;j<7;++j)for(int k=j+1;k<7;++k)r.push_back((1u<<b[i])|(1u<<b[j])|(1u<<b[k]));
    array<vector<Item>,12> retained;
    auto visit=[&](U t){
        ++tracesTested;U left=bads(t,l);unsigned ok=0;for(int i=0;i<12;++i)if(!(shapes[i]&left))ok|=1u<<i;if(!ok)return;
        Word right=marked(t,r,false);bool keep=false;for(Word v:qOrient)if(!(right&v)){keep=true;break;}if(!keep)return;
        int s=pop(t),cap=s==0?100000:s==1?20:s==2?6:s==3?2:1;U hit=0;Word second=0;
        if(s>0&&s<4){cap-=pop(fixedMask(t,pstar));hit=fixedMask(t,l);second=marked(t,r,true);}
        for(;ok;ok&=ok-1){int i=__builtin_ctz(ok);int v=cap-pop(hit&shapes[i]);if(v>0)retained[i].push_back({right,second,v});}
    };
    visit(0);for(int i=0;i<labelCount;++i){U a=1u<<i;visit(a);for(int j=0;j<i;++j){U b=a|(1u<<j);visit(b);for(int k=0;k<j;++k){U c=b|(1u<<k);visit(c);for(int h=0;h<k;++h)visit(c|(1u<<h));}}}
    for(int i=0;i<12;++i)for(int j=0;j<(int)qOrient.size();++j){++shapePairs;Word v=qOrient[j];int sum=0;for(auto s:retained[i])if(!(s.bad&v))sum+=max(0,s.net-__builtin_popcountll(s.hit&v));hiExt=max(hiExt,sum);if(sum>=familySize-38){++positive;cout<<"open "<<boardID<<' '<<i<<' '<<j<<' '<<sum<<'\n';}}
}
int main(int argc,char**argv){
    if(argc!=7)return 2;int lo=atoi(argv[4]),hi=atoi(argv[5]);familySize=atoi(argv[6]);ifstream a(argv[2]),b(argv[3]);U s;Word t;while(a>>s)shapes.push_back(s);while(b>>t)qOrient.push_back(t);if(shapes.size()!=12||qOrient.size()!=210)return 3;
    for(int off:{0,6})for(auto f:faces)if(off==0||f!=faces[0])pstar.push_back((1u<<(off+f[0]))|(1u<<(off+f[1]))|(1u<<(off+f[2])));
    ifstream in(argv[1]);Block L;array<int,7> R;for(boardID=0;in>>labelCount;++boardID){for(int&k:L)in>>k;for(int&k:R)in>>k;if(boardID>=hi)break;if(boardID>=lo)test(L,R);}
    cout<<"summary "<<lo<<' '<<hi<<" boards "<<boards<<" placements "<<shapePairs<<" traces "<<tracesTested<<" max_outside "<<hiExt<<" positive_at_"<<familySize<<' '<<positive<<'\n';
}
