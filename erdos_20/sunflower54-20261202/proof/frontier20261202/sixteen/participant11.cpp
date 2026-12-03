// Exhaustively align two complete high stars on a fourteen-point board.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <unordered_set>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
int minimumLower(){const char* s=getenv("SUN18_MINIMUM_LOWER");if(!s)throw runtime_error("missing minimum degree lower endpoint");return stoi(s);}
int minimumUpper(){const char* s=getenv("SUN18_MINIMUM_UPPER");if(!s)throw runtime_error("missing minimum degree upper endpoint");return stoi(s);}
#ifndef BOARD_SIZE
#define BOARD_SIZE 14
#endif
constexpr int V=BOARD_SIZE,p=1<<(V-1),full=(1<<V)-1,columns=(V-2)*(V-3)*(V-4)*(V-5)/24;
#ifdef PARTNER11
constexpr int lowestPartner=11;
#elif defined(PARTNER12)
constexpr int lowestPartner=12;
#else
constexpr int lowestPartner=V==14?16:V==15?14:13;
#endif
using Bits=bitset<columns>;
int pop(int a){return popcount(unsigned(a));}

bool secondaryCompatible(const vector<int>& shape,int coordinate){
    static const auto domains=[](){
        ifstream f("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261202/sixteen/domain55.txt");assert(f);map<vector<int>,int> table;
        int d,mask;while(f>>d>>mask){vector<int> key(d);for(int& z:key)f>>z;assert(table.emplace(key,mask).second);}
        assert(table.size()>20000);return table;
    }();
    vector<int> key=shape;sort(key.begin(),key.end());int used=0;for(int e:key)used|=e;
    int pos=min<int>(coordinate,bit_width(unsigned(used)));
    return (domains.at(key)>>pos)&1;
}

int requiredWeight(int n,int mate){
    int edges=n*mate/2;
#ifdef NEW_EDGE_CEILINGS
    if(n==55)edges=min(edges,521);
    if(n==56)edges=min(edges,555);
#endif
    return 6*n*(n+1)-12*edges;
}
vector<int> verts(int a){vector<int> v;for(;a;a&=a-1)v.push_back(countr_zero(unsigned(a)));return v;}
bool sf(int a,int b,int c){return (a&b)==(a&c)&&(a&b)==(b&c);}
#ifdef EXACT_TAIL
#include "pair_tail.hpp"
#endif
#ifdef FAST_COLORS
#include "fast_colors18.hpp"
#endif
struct Template{int d,span;vector<int> f,roles,orbit;};
vector<Template> all;
vector<int> representatives(Template& h){
    h.orbit.resize(h.span);
    int n=h.span,deg[V]={},pairs[V][V]={};vector<bool> literal(1<<n);
    for(int t:h.f){
        literal[t]=true;auto pts=verts(t);
        for(int a:pts){deg[a]++;for(int b:pts)pairs[a][b]++;}
    }
    auto same=[&](int a,int b){
        if(deg[a]!=deg[b])return false;
        vector<int> dom(n,-1);dom[a]=b;
        auto rec=[&](auto&& self,int remaining,int free)->bool{
            if(!remaining)return true;
            int u=-1,chosen=0,size=n+1;
            for(int i:verts(remaining)){
                int allowed=0;
                for(int j:verts(free)){
                    if(deg[i]!=deg[j])continue;
                    bool ok=true;for(int k=0;k<n;k++)if(dom[k]>=0&&pairs[i][k]!=pairs[j][dom[k]])ok=false;
                    if(ok)allowed|=1<<j;
                }
                int count=pop(allowed);if(count<size){size=count;u=i;chosen=allowed;}
            }
            for(int j:verts(chosen)){
                bool ok=true;for(int t=0;t<n;t++)if(dom[t]>=0)
                    for(int k=0;k<t;k++)if(dom[k]>=0&&literal[(1<<u)|(1<<t)|(1<<k)]!=literal[(1<<j)|(1<<dom[t])|(1<<dom[k])])ok=false;
                if(ok){dom[u]=j;if(self(self,remaining^(1<<u),free^(1<<j)))return true;dom[u]=-1;}
            }
            return false;
        };
        return rec(rec,((1<<n)-1)^(1<<a),((1<<n)-1)^(1<<b));
    };
    vector<int> reps;
    for(int i=0;i<n;i++){
        bool fresh=true;for(int r:reps)if(same(i,r)){fresh=false;h.orbit[i]=r;break;}
        if(fresh){reps.push_back(i);h.orbit[i]=i;}
    }
    return reps;
}
#ifdef ROOT_ORBITS
#ifdef COMPACT_ORBITS
#include "../../frontier20261127/regular17/compact_root_orbits.hpp"
#else
#include "root_orbits.hpp"
#endif
#endif
#ifdef THIRD_STAR
#include "third_star.hpp"
#endif
#ifndef MATE_CAP
#define MATE_CAP 19
#endif
#ifdef PARTIAL_PRICES
#ifdef GENERAL_FOUR
#include "../../frontier20261127/regular17/four_mark_prices.hpp"
#else
#include "partial_mark_prices.hpp"
#endif
#endif
#ifdef DONOR_SELECTION
#include "donor18.hpp"
#endif
#ifdef ROOT95_GATE
#include "root95_gate_nov27.hpp"
#endif
#ifdef GENERAL_RECIPROCAL
#include "ordinary_pair_geometry.hpp"
#endif
#ifdef ROOT_EDGE_SCORES
#include "edge18.hpp"
#endif
#ifdef SEGMENT_JOURNAL
#include "../../frontier20261127/board17_general/segment_journal.hpp"
#endif
#include "anchor16.hpp"
#include "participant_shared.hpp"
#include "root_frames.hpp"
#include "mate_bounds.hpp"
#include "global19_caps.hpp"
#include "anchor_isomorphisms.hpp"
struct Search { AnchorIsomorphisms iso;RootFrames rootframes;LocalMateBounds localMate;SecondaryGate secondary;
    Anchor16 anchor16;SharedGate55 shared55;
#ifdef SEGMENT_JOURNAL
    SegmentJournal journal;std::set<std::pair<int,int>> imported;
#endif
#ifdef ROOT_EDGE_SCORES
    RootEdgeScores edgeScores;
#endif
#ifdef GENERAL_RECIPROCAL
    GeneralReciprocal reciprocal;
#endif
    int debugTemplate=-1;
#ifdef ROOT95_GATE
    Root95Gate rootedGate;
#endif
#ifdef FAST_COLORS
    static_assert(V<=24); // Actual tail masks avoid the top (p) bit. Source triples fit in the other V-1 labels.
    std::array<Bits,columns> firstConflict;
    std::map<const Template*,StarWitness> sourceWitness;
    bool fastColors(const std::vector<int>& ext,const std::vector<int>& ids,const std::array<int,V>& mapping,
                    int unused,const Template& h,const StarWitness& witness,bool reverse){
        int inv[V]{};
        for(int j=0;j<h.span;j++)inv[std::countr_zero(unsigned(mapping[j]))]=1<<j;
        std::vector<int> src(ext.size());
        for(int i=0;i<int(ext.size());i++)for(int t=ext[i];t;t&=t-1)src[i]|=inv[std::countr_zero(unsigned(t))];
        std::vector<std::vector<int>> groups;
        for(int k=0;k<int(ext.size());k++){
            int i=reverse?int(ext.size())-1-k:k;bool taken=false;
            for(auto& g:groups){
                bool fits=true;
                for(int j:g)if(!firstConflict[ids[i]].test(ids[j]) &&
                    (((ext[i]&ext[j]&unused)!=0)||!witness.forbids(src[i],src[j]))){fits=false;break;}
                if(fits){g.push_back(i);taken=true;break;}
            }
            if(!taken){groups.push_back({i});if(int(groups.size())>=need)return true;}
        }
        return false;
    }
#endif
#ifdef DONOR_SELECTION
    DonorSelection donor;
#endif
#ifdef PARTIAL_PRICES
    PartialMarkPrices prices;
#ifdef ROLE_PRICES
    int firstDonation;
    static int siteDonation(const vector<int>& f,int point){
        int total=0;
        for(int r:f)if(r&point){
            total+=3*int(f.size());for(int t:f){int k=pop(r&t);total+=k==0?3:k==2?-1:0;}
        }
        return total;
    }
#endif
#endif
#ifdef THIRD_STAR
    ThirdStars third;
    std::array<ThirdStars::Slice,V> firstSlice;
    std::array<int,V> commonVertex{};
    int lowerDegree,firstWeight,secondWeight;
    static int weight(const vector<int>& f){
        int w=3*f.size()*f.size();
        for(int i=0;i<int(f.size());i++)for(int j=0;j<i;j++){
            int t=pop(f[i]&f[j]);w+=(t==0?6:t==2?-2:0);
        }
        return w;
    }
    bool thirdCheck(const vector<int>& fixed){
        int total=firstWeight+secondWeight;
        std::array<ThirdStars::Slice,V> second;
        for(int i=D;i<int(fixed.size());i++){
            int t=fixed[i]^q;for(int a=t;a;a&=a-1){int bit=a&-a;second[std::countr_zero(unsigned(bit))].add(t^bit);}
        }
#ifdef UNIVERSAL_FLAGS
        int e=int(fixed.size())-D+co;
        int deficit=(V-2)*ecap-(4*N-D-e);
        if(deficit<0)return false;
        vector<int> dp(deficit+1,-1000000);dp[0]=total;
        for(int j=0;j<V;j++)if((1<<j)!=p&&(1<<j)!=q){
            auto it=third.possible.find(ThirdStars::key(firstSlice[j],second[j],commonVertex[j]));
            if(it==third.possible.end())return false;
            vector<int> next(deficit+1,-1000000);
            for(auto choice:it->second)if(choice.d>=lowerDegree&&choice.d<=ecap){
                int loss=ecap-choice.d, w=choice.d==D?min(choice.w,firstWeight):choice.w;
                for(int t=0;t+loss<=deficit;t++)next[t+loss]=max(next[t+loss],dp[t]+w);
            }
            dp.swap(next);
        }
        return dp[deficit]>=requiredWeight(N,MATE_CAP);
#else
        for(int j=0;j<V;j++)if((1<<j)!=p&&(1<<j)!=q){
            int w;
            if(!df[j]||(!commonVertex[j]&&!second[j].mask))w=firstWeight;
            else w=third.ceiling(firstSlice[j],second[j],commonVertex[j],lowerDegree,ecap);
            if(w<0)return false;
            total+=w;
        }
        return total>=requiredWeight(N,MATE_CAP);
#endif
    }
#endif
#ifdef ROOT_ORBITS
    RootOrbits rootGroup;
#ifdef SECOND_ORBITS
    // Each entry lists earlier source labels whose images must be smaller.
    map<pair<const Template*,int>,array<int,V>> sourceOrder;
#endif
#endif
    int N,D,q,co,thresh,ecap,need,minimum,partner;
    vector<int> F,A,cross;array<Bits,full+1> allow;
    array<Bits,V> has;array<int,V> df,pairFreq;
#ifdef MATE_CORE
    std::array<Bits,columns> meetsOutside;
    std::array<int,columns> missedRoot;
#ifdef LOCAL_SHORE12
    std::array<int,columns> missedShared;
    std::array<int,columns> firstMateLimit;
    int lastFixedPenalty=0;
    static int shoreLimit(const vector<int>& rows,int center,int row,int count){
#ifdef ALL_TWELVE_CLOSED
        return count>=12?std::min(MATE_CAP,18):count==11?std::min(MATE_CAP,19):MATE_CAP;
#else
        if(count<12)return MATE_CAP;
        if(count>12)return std::min(MATE_CAP,18);
        std::array<int,12> link{};int k=0;for(int r:rows)if((r&center)&&!(r&row))link[k++]=r^center;
        assert(k==12);
        for(int x=link[0];x;x&=x-1){int a=x&-x,common=full;
            for(int t:link)if(!(t&a))common&=t;
            if(common)return std::min(MATE_CAP,19);
        }
        return std::min(MATE_CAP,18);
#endif
    }
#endif

    array<int,full+1> singletonIndex{};
    vector<array<Bits,4>> singletonMasks;
    bool rootCellCapacity(const Bits& live,const vector<int>& fixed){
        const int spare=int(live.count())-need;
        if(spare<0)return false;
        for(int row:fixed){
            int g=0;array<int,V> singles{};
            for(int other:fixed){int hit=row&other;if(!hit)g++;else if(!(hit&(hit-1)))singles[countr_zero(unsigned(hit))]++;}
            int options=int((rowMeets[row]&live).count()),disj=spare+need-options;
            array<int,4> already{},allowed{};int totalSingle=0,seen=0,heavy=0,at=0;
            for(int v:verts(row)){
                already[at]=singles[v];allowed[at]=(live&singletonMasks[singletonIndex[row]][at]).count();
                if(already[at]+max(0,allowed[at]-spare)>=9)heavy++;
                totalSingle+=allowed[at];seen+=already[at];at++;
            }
            int needSingleton=need-((spare+need)-totalSingle),bestRetained=-1;
            for(int heavyIndex=0;heavyIndex<4;heavyIndex++)for(int maximum=0;maximum<=10;maximum++){
                bool ok=true;int possible=0;
                for(int i=0;i<4;i++){
                    int ceiling=(i==heavyIndex?maximum:min(maximum,16-maximum));
                    int lower=already[i]+max(0,allowed[i]-spare);
                    if(lower>ceiling){ok=false;break;}
                    possible+=min(allowed[i],ceiling-already[i]);
                }
                if(ok)bestRetained=max(bestRetained,possible);
            }
            if(needSingleton>bestRetained)return false;
            if(heavy>=2)return false;
            bool anyHeavy=false;
            for(int i=0;i<4;i++){
                int one=totalSingle-allowed[i],base=2*g+seen-already[i];
                int limit=base+max(0,disj+one-spare)+max(0,disj-spare);
                if(limit>60)return false;
                int count=options-totalSingle+min(disj,20-g);bool valid=g<=20;
                for(int j=0;j<4;j++){int cap=(i==j?10:8)-already[j];if(cap<0){valid=false;break;}count+=min(cap,allowed[j]);}
                anyHeavy|=valid&&count>=need;
            }
            if(!anyHeavy)return false;
        }
        return true;
    }
    bool prefixCapacity(const Bits& live,const vector<int>& fixed){
        const int available=live.count();
        if(available<need)return false;
        array<int,V> deg{},lo{},hi{},must{},can{};
        for(int r:fixed)for(int t=r;t;t&=t-1)++deg[countr_zero(unsigned(t))];
        vector<int> spots;int freeSlack=0;bool lowPossible=deg[countr_zero(unsigned(q))]<=minimumUpper();
        for(int j=0;j<V-1;j++)if(q!=(1<<j)){
            spots.push_back(j);
            int yes=(live&has[j]).count();
            lo[j]=max(0,minimumLower()-deg[j]);hi[j]=ecap-deg[j];
            must[j]=max(0,need-available+yes);can[j]=min(need,yes);
            if(can[j]<lo[j]||must[j]>hi[j])return false;
            lowPossible|=(deg[j]+must[j]<=minimumUpper());
            freeSlack+=min(hi[j],can[j]);
        }
        if(!lowPossible || freeSlack<4*need || !rootCellCapacity(live,fixed))return false;
        // Test all prefixes by unavoidable pressure and by cumulative shortage.
        for(int mode=0;mode<2;mode++){
            sort(spots.begin(),spots.end(),[&](int j,int k){
                int a=mode?can[j]-lo[j]:hi[j]-must[j],b=mode?can[k]-lo[k]:hi[k]-must[k];
                return a!=b?a<b:j<k;
            });
            std::array<Bits,5> ge;ge[0]=live;int caps=0,demands=0;
            for(size_t pos=0;pos<spots.size();pos++){
                int j=spots[pos];caps+=hi[j];demands+=lo[j];
                for(int t=4;t>0;--t)ge[t]|=(ge[t-1]&has[j]);
                if(pos<1||pos+1==spots.size())continue;
                int least=0,most=0;
                for(int t=1;t<=4;t++){int ct=ge[t].count();least+=max(0,need-available+ct);most+=min(need,ct);}
                if(least>caps||most<demands)return false;
            }
        }
        return true;
    }
    bool mateCore(Bits& live,const vector<int>& fixed,int globalUpper=10000000){
        std::array<int,columns> required{};
#ifdef LOCAL_SHORE12
        std::array<unsigned char,columns> lowerLoss{};
#endif
        for(auto i=live._Find_first();i<columns;i=live._Find_next(i)){
            int dis=missedRoot[i];
            for(int j=D;j<int(fixed.size());j++)dis+=!(fixed[j]&A[i]);
            int cap=MATE_CAP;
#ifdef LOCAL_SHORE12
            cap=std::min(firstMateLimit[i],shoreLimit(fixed,q,A[i],dis-missedRoot[i]+missedShared[i]));
            lowerLoss[i]=MATE_CAP-cap;
#endif
            if(dis>cap){live.reset(i);continue;}
            required[i]=need+dis-cap;
        }
        while(true){
            if(int(live.count())<need)return false;
            auto previous=live;
            for(auto i=live._Find_first();i<columns;i=live._Find_next(i)){
                if(required[i]>0&&int((live&meetsOutside[i]).count())<required[i])live.reset(i);
            }
            if(previous==live){
                if(!prefixCapacity(live,fixed))return false;
#ifdef LOCAL_SHORE12
                int penalty=lastFixedPenalty,free0=0,free1=0;
                for(auto i=live._Find_first();i<columns;i=live._Find_next(i)){free0+=lowerLoss[i]==0;free1+=lowerLoss[i]<=1;}
                penalty+=std::max(0,need-free0)+std::max(0,need-free1);
                int floor=6*N*(N+1)-6*N*MATE_CAP+6*penalty;
                if(floor>globalUpper)return false;
#endif
                return true;
            }
        }
    }
#endif
    long long compatible=0,pruned=0,leaves=0,scored=0,open=0;
    int maxpool=0;
#ifdef FAST_CAPACITY
    array<Bits,full+1> rowMeets;
    array<unsigned,full+1> missedFirst;
#endif
    bool capacity(Bits bits,const vector<int>& mandatory){
#ifdef FAST_CAPACITY
        const int qExtra=int(mandatory.size())-D;
#ifdef LOCAL_SHORE12
        lastFixedPenalty=0;
#endif
        array<int,V> fixeddegree=df;
        array<int,20> missed{};
        for(int i=D;i<int(mandatory.size());i++){
            const int r=mandatory[i];
            for(int t=r^q;t;t&=t-1)++fixeddegree[countr_zero(unsigned(t))];
            auto dis=missedFirst[r];
            int mateLimit=MATE_CAP;
#ifdef LOCAL_SHORE12
            mateLimit=localMate.cap[r];assert(localMate.miss[r]==popcount(dis));
            lastFixedPenalty+=MATE_CAP-mateLimit;
#endif
            int req=need-mateLimit+popcount(dis);
            if(req>0&&int((rowMeets[r]&bits).count())<req)return false;
            for(;dis;dis&=dis-1)++missed[countr_zero(dis)];
        }
        int du=0;
        for(int j=0;j<V-1;j++)if((1<<j)!=q){
            if(fixeddegree[j]>ecap)return false;
            du+=min(ecap,fixeddegree[j]+int((bits&has[j]).count()));
        }
        if(du<4*N-D-(qExtra+co))return false;
        for(int i=0;i<D;i++){
            int mateLimit=MATE_CAP;
#ifdef LOCAL_SHORE12
            mateLimit=shoreLimit(mandatory,q,F[i],missed[i]);
            lastFixedPenalty+=MATE_CAP-mateLimit;
#endif
            int req=need-mateLimit+missed[i];
            if(req>0&&int((rowMeets[F[i]]&bits).count())<req)return false;
        }
        return int(bits.count())>=need;
#else
        int slack=bits.count()-need,du=0;
        array<int,V> fixeddegree{};
        for(int r:mandatory)for(int x:verts(r))fixeddegree[x]++;
        for(int i=0;i<V;i++){
            int avail=(bits&has[i]).count();
            if(i!=V-1 && (1<<i)!=q){
                if(fixeddegree[i]>ecap)return false;
                du+=min(ecap,fixeddegree[i]+avail);
            }
        }
        if(du<4*N-D-(int(mandatory.size())-D+co))return false;
        for(int r:mandatory){
            int met=0;for(int t:mandatory)met+=bool(r&t);
            Bits a;for(int x:verts(r))a|=has[x];
            if(met+int((a&bits).count())<N-MATE_CAP)return false;
        }
        return slack>=0;
#endif
    }
    bool colors(const vector<int>&fixed,const vector<int>& ext){
        vector<vector<int>> groups;
        for(int x:ext){
            bool used=false;
            for(auto&g:groups){
                bool fits=true;for(int y:g){
                    bool clash=false;for(int r:fixed)if(sf(x,y,r)){clash=true;break;}
                    if(!clash){fits=false;break;}
                }
                if(fits){g.push_back(x);used=true;break;}
            }
            if(!used){groups.push_back({x});if(int(groups.size())>=need)return true;}
        }
        return false;
    }
    void question(const vector<int>& f,int point){
#ifdef GENERAL_RECIPROCAL
        reciprocal.root(f,point);
#endif
        anchor16.setup("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261202/sixteen/anchor_under20.txt",f,1<<point);
        iso.cache.clear();F.clear();A.clear();cross.clear();df.fill(0);pairFreq.fill(0);has.fill(Bits());q=1<<point;
#ifdef ROLE_PRICES
        firstDonation=siteDonation(f,q);
#endif
        for(int t:f){
            F.push_back(t|p);for(int i:verts(t))df[i]++;if(t&q)cross.push_back(t^q);
        }
#ifdef ROOT_ORBITS
        rootGroup.build(f,point);
#endif
#ifdef THIRD_STAR
        firstSlice={};commonVertex.fill(0);
        for(int t:f){
            if(t&q){
                int a=t^q;for(int j:verts(a))commonVertex[j]|=a^(1<<j);
            }else for(int j:verts(t))firstSlice[j].add(t^(1<<j));
        }
#endif
        co=cross.size();sort(cross.begin(),cross.end());
#ifdef ROOT_EDGE_SCORES
        edgeScores.root(f,q,firstSlice,commonVertex,N);
#endif
        for(int order=0;order<=full;order++){
#ifdef ALT_ORDER
            int t=full-order;
#else
            int t=order;
#endif
            if(pop(t)!=4||(t&(p|q)))continue;
            int j=A.size();A.push_back(t);for(int x:verts(t))has[x].set(j);
        }
        assert(A.size()==columns);
#ifdef MATE_CORE
        for(int i=0;i<int(A.size());i++){
            meetsOutside[i].reset();for(int j:verts(A[i]))meetsOutside[i]|=has[j];
            missedRoot[i]=0;for(int row:F)missedRoot[i]+=!(A[i]&row);
#ifdef LOCAL_SHORE12
            missedShared[i]=0;for(int row:F)if(row&q)missedShared[i]+=!(A[i]&row);
            firstMateLimit[i]=localMate.cap[A[i]];assert(localMate.miss[A[i]]==missedRoot[i]);
#endif
        }
#endif
#ifdef FAST_COLORS
        StarWitness first;first.build(f);
        for(int i=0;i<int(A.size());i++){
            for(int j=0;j<=i;j++){
                bool hit=first.forbids(A[i],A[j]);firstConflict[i].set(j,hit);firstConflict[j].set(i,hit);
            }
        }
#endif
#ifdef FAST_CAPACITY
        singletonMasks.clear();
        for(int r=0;r<=full;r++)if(pop(r)==4&&(r&(p|q))){
            singletonIndex[r]=singletonMasks.size();array<Bits,4> projected;int h=0;
            for(int j:verts(r)){Bits other;for(int k:verts(r^(1<<j)))other|=has[k];projected[h++]=has[j]&~other;}
            singletonMasks.push_back(projected);
            auto& hits=rowMeets[r];hits.reset();
            for(int t=r;t;t&=t-1)hits|=has[countr_zero(unsigned(t))];
            unsigned bad=0;
            for(int i=0;i<D;i++)if(!(r&F[i]))bad|=1u<<i;
            missedFirst[r]=bad;
        }
#endif
        for(int r=0;r<=full;r++)if(pop(r)==4 && (r&q)){
            auto& ok=allow[r];ok.set();
            for(int t:F)if(r!=t)for(int j=0;j<int(A.size());j++)if(sf(t,r,A[j]))ok.reset(j);
        }
    }
    void match(const Template& H,int u){ if(!secondaryCompatible(H.f,u))return;
        int shared=0,mask=0,exact=0;vector<int> nearGraph;
        for(int t:H.f)if(t&(1<<u)){shared++;nearGraph.push_back(t^(1<<u));mask|=t^(1<<u);}
        if(shared!=co)return;
#ifdef FAST_COLORS
        auto [cacheIt,fresh]=sourceWitness.try_emplace(&H);if(fresh)cacheIt->second.build(H.f);
        const auto& witness=cacheIt->second;
#endif
#ifdef THIRD_STAR
        secondWeight=weight(H.f);
        if(H.d==D&&secondWeight>firstWeight)return;
#endif
        int actual=0;for(int v:cross)actual|=v;
        if(pop(mask)!=pop(actual))return;
        auto labels=verts(mask),images=verts(actual);array<int,V> mapping{};mapping[u]=p;
        vector<int> rest=verts(((1<<H.span)-1)^mask^(1<<u)),order;
        int used=(1<<u)|mask;
#ifdef ALT_ORDER
        reverse(rest.begin(),rest.end());
#endif
        while(!rest.empty()){
            int best=-1,score=-1;
            for(int x:rest){
                int z=0;for(int t:H.f)if((t>>x&1)&&!(t>>u&1))z+=1<<(2*pop(t&used));
                if(z>score){best=x;score=z;}
            }
            used|=1<<best;order.push_back(best);rest.erase(find(rest.begin(),rest.end(),best));
        }
        vector<vector<int>> at(order.size()+1);
        for(int r:H.f)if(!(r>>u&1)){
            int last=0;for(int h=0;h<int(order.size());h++)if(r>>order[h]&1)last=h+1;
            at[last].push_back(r);
        }
        auto move=[&](int r){int m=0;for(;r;r&=r-1)m|=mapping[countr_zero(unsigned(r))];return m;};
        need=N-D-H.d+co;minimum=4*N-D-H.d-(V-3)*ecap;
        // Precompute which labels can be swapped by a single transposition preserving the complete link.
#ifdef THIRD_STAR
        array<ThirdStars::Slice,V> qproj{};
        array<int,V> qcommon{},imageMask{};vector<vector<int>> checkNow(order.size()+1);
        for(int x=0;x<H.span;x++)if(x!=u){
            int dependency=1<<x;
            for(int r:H.f)if(r>>x&1){
                int t=r^(1<<x);
                if(t>>u&1)qcommon[x]|=t^(1<<u);
                else {qproj[x].add(t);dependency|=t;}
            }
            for(int y=0;y<V-1;y++)if((1<<y)!=q){
                if(!df[y] || third.coarse.count(ThirdStars::partial(firstSlice[y],qproj[x],commonVertex[y],qcommon[x])))imageMask[x]|=1<<y;
            }
            int last=0;
            for(int j=0;j<int(order.size());j++)if(dependency>>order[j]&1)last=j+1;
            checkNow[last].push_back(x);
        }
#endif
#ifdef PARTIAL_PRICES
        using Cost=PartialMarkPrices::Cost;
        array<array<Cost,V>,V> coarseScore{};
        array<Cost,V> bestScore{};Cost initialUpper{},priceFloor{};
        int deficit=(V-2)*ecap-4*N+D+H.d;
        if(deficit<0)return;
        for(int j=0;j<PartialMarkPrices::count;j++){
#ifdef ROLE_PRICES
            int a=PartialMarkPrices::a[j],b=PartialMarkPrices::b[j],c=PartialMarkPrices::c[j];
            int unit=6*(N+1-MATE_CAP);
#ifdef GENERAL_FOUR
            int e=PartialMarkPrices::e[j],incoming=siteDonation(H.f,1<<u);
            initialUpper[j]=a*(firstWeight+secondWeight)+b*(firstWeight-firstDonation)+c*(secondWeight-incoming)+e*(firstDonation+incoming);
            priceFloor[j]=a*requiredWeight(N,MATE_CAP)+unit*(b*(D-co)+c*(H.d-co)+e*co)-PartialMarkPrices::price[j]*deficit;
#else
            initialUpper[j]=a*(firstWeight+secondWeight)+b*(firstWeight+siteDonation(H.f,1<<u))+c*(secondWeight+firstDonation);
            priceFloor[j]=a*requiredWeight(N,MATE_CAP)+b*unit*D+c*unit*H.d-PartialMarkPrices::price[j]*deficit;
#endif
#else
            initialUpper[j]=firstWeight+secondWeight;
            priceFloor[j]=requiredWeight(N,MATE_CAP)-PartialMarkPrices::price[j]*deficit;
#endif
        }
        for(int y=0;y<V-1;y++)if((1<<y)!=q){
            bestScore[y]=PartialMarkPrices::absent();
            if(H.span<V-1 && !commonVertex[y]){
                ThirdStars::Slice empty;
                bestScore[y]=prices.get(1,ThirdStars::partial(firstSlice[y],empty,0,0));
            }
            for(int x=0;x<H.span;x++)if(x!=u){
                auto k=ThirdStars::partial(firstSlice[y],qproj[x],commonVertex[y],qcommon[x]);
                auto& c=coarseScore[x][y];c=prices.get(1,k);
                if(pop(commonVertex[y])!=pop(qcommon[x]))c=PartialMarkPrices::absent();
                for(int j=0;j<PartialMarkPrices::count;j++)bestScore[y][j]=max(bestScore[y][j],c[j]);
            }
            for(int j=0;j<PartialMarkPrices::count;j++)initialUpper[j]+=bestScore[y][j];
        }
        for(int j=0;j<PartialMarkPrices::count;j++)if(initialUpper[j]<priceFloor[j])return;
#endif
#ifdef GENERAL_RECIPROCAL
        reciprocal.prepare(H,u,N,D,ecap,firstWeight,secondWeight);
#endif
#ifdef ROOT_EDGE_SCORES
        if(!edgeScores.prepare(H,u,firstSlice,qproj,commonVertex,qcommon,D))return;
#endif
#ifdef SECOND_EDGE_SCORES
        if(!edgeScores.sourcePrepare(H,u,q,firstSlice,qproj,commonVertex,qcommon))return;
#endif
        secondary.prepare(q,H,u);
        auto sorted=H.f;sort(sorted.begin(),sorted.end());array<int,V> equiv{};
        for(int i=0;i<H.span;i++)for(int j=0;j<i;j++)if(j!=u&&i!=u){
            auto perm=sorted;for(int& r:perm)if(((r>>i)^(r>>j))&1)r^=(1<<i)|(1<<j);
            sort(perm.begin(),perm.end());if(perm==sorted){equiv[i]|=1<<j;equiv[j]|=1<<i;}
        }
#ifdef SECOND_ORBITS
        auto it=sourceOrder.find({&H,u});
        if(it==sourceOrder.end()){
            RootOrbits group;group.build(H.f,u);
            vector<int> sequence=labels;sequence.insert(sequence.end(),order.begin(),order.end());
            array<int,V> prior{};int fixedSource=(1<<u)|p;
            for(int x:sequence){
                for(const auto& perm:group.group)if(!(perm.moved&fixedSource)){
                    int y=perm.image[x];if(x!=y)prior[y]|=1<<x;
                }
                fixedSource|=1<<x;
            }
            it=sourceOrder.emplace(make_pair(&H,u),prior).first;
        }
        const auto& sourcePrior=it->second;
#endif
        const auto bindSteps=secondary.steps(labels,order);
        const auto& matches=iso.get(nearGraph,cross,labels,images);
        for(const auto& images:matches){
            for(int j=0;j<int(labels.size());j++)mapping[labels[j]]=1<<images[j];
            vector<int> graph;for(int r:nearGraph)graph.push_back(move(r));
            sort(graph.begin(),graph.end());assert(graph==cross);
            if(!rootframes.allows(q,F,H,u,mapping,secondWeight))continue;
            compatible++;if(!shared55.anchors(anchor16,H,u,mapping,q,firstSlice,qproj,commonVertex,qcommon))continue;
#ifdef SECOND_ORBITS
            bool minimalSource=true;
            for(int x:labels)for(int prev:verts(sourcePrior[x]))if(mapping[x]<mapping[prev])minimalSource=false;
            if(!minimalSource)continue;
#endif
#ifdef ROOT_ORBITS
            int available=full^p^q;bool representative=true;
            for(int a:images){
                if(!(rootGroup.choices(available)&(1<<a))){representative=false;break;}
                available^=1<<a;
            }
            if(!representative)continue;
#endif
#ifdef GENERAL_RECIPROCAL
            if(!reciprocal.anchors(labels,mapping))continue;
#endif
#ifdef ROOT95_GATE
            if(!rootedGate.allows(q,u,H,labels,mapping))continue;
#endif
#ifdef THIRD_STAR
            bool eligible=true;for(int x:labels)if(!(mapping[x]&imageMask[x]))eligible=false;
            if(!eligible)continue;
            auto constrainedImages=imageMask;
            if(!secondary.reduce(H,u,q,labels,mapping,constrainedImages))continue;
#endif
#ifdef PARTIAL_PRICES
            Cost anchorUpper=initialUpper;bool priced=true;
            for(int j=0;j<PartialMarkPrices::count;j++){
                anchorUpper[j]-=6*(PartialMarkPrices::b[j]+PartialMarkPrices::c[j])*shared55.totalLoss+6*PartialMarkPrices::c[j]*secondary.earlyTotal+6*PartialMarkPrices::a[j]*max(0,shared55.totalLoss+secondary.earlyTotal-3);
                if(anchorUpper[j]<priceFloor[j])priced=false;
            }
            if(!priced)continue;
            for(int x:labels){
                int y=countr_zero(unsigned(mapping[x]));
                if(!PartialMarkPrices::update(anchorUpper,bestScore[y],coarseScore[x][y],priceFloor)){priced=false;break;}
            }
            if(!priced)continue;
#endif
#ifdef ROOT_EDGE_SCORES
            auto rowBound=edgeScores.initial;bool rowFit=true;
            for(int x:labels)if(!edgeScores.bind(rowBound,countr_zero(unsigned(mapping[x])),x))rowFit=false;
#ifdef SECOND_EDGE_SCORES
            auto sourceBound=edgeScores.sourceInitial;
            for(int x:labels)if(!edgeScores.sourceBind(sourceBound,x,countr_zero(unsigned(mapping[x]))))rowFit=false;
#endif
            if(!rowFit)continue;
#endif
            Bits initial;initial.set();for(int z=0;z<int(A.size());z++)if(secondary.rowLimit[A[z]]<0)initial.reset(z);vector<int> fixed=F;
            auto visit=[&](auto&& self,int depth,int free,Bits live
#ifdef PARTIAL_PRICES
                           ,Cost bound,int forcedLoss
#endif
                        )->void{
#ifdef THIRD_STAR
                for(int x:checkNow[depth]){
                    int y=countr_zero(unsigned(mapping[x]));if(!df[y])continue;
#ifdef FAST_SIGNATURES
                    const auto exactKey=ThirdStars::mappedKey(firstSlice[y],qproj[x],commonVertex[y],mapping);
                    const auto& exact=prices.get(0,exactKey);
                    if(exact[0]==PartialMarkPrices::missing||
                       !PartialMarkPrices::update(bound,coarseScore[x][y],exact,priceFloor)){pruned++;return;}
#else
                    ThirdStars::Slice b;
                    for(int r:qproj[x].edges)b.add(move(r));
#ifdef PARTIAL_PRICES
                    auto k=ThirdStars::key(firstSlice[y],b,commonVertex[y]);
                    if(!PartialMarkPrices::update(bound,coarseScore[x][y],prices.get(0,k),priceFloor)){pruned++;return;}
#endif
                    if(third.ceiling(firstSlice[y],b,commonVertex[y],lowerDegree,ecap)<0){pruned++;return;}
#endif
                }
#endif
                size_t base=fixed.size();
                for(int r:at[depth]){
                    int t=q|move(r);fixed.push_back(t);live&=allow[t];
                    int qlimit=secondary.limit(r,mapping);
                    if(qlimit<0){pruned++;fixed.resize(base);return;}
                    assert(qlimit<=localMate.cap[t]);
#ifdef TRACK_SHORE_PRICES
                    // Each such forced donor-only row has at most 18 disjoint
                    // mates. Its contribution to both global and donor row
                    // floors is twelve above the baseline for twenty mates.
                    if(popcount(missedFirst[t])>=12){
                        for(int j=0;j<PartialMarkPrices::count;j++){
                            bound[j]-=6*(MATE_CAP-18)*(PartialMarkPrices::a[j]+PartialMarkPrices::c[j]);
                            if(bound[j]<priceFloor[j]){pruned++;fixed.resize(base);return;}
                        }
                    }
#endif
                }
                if(int(live.count())<need){pruned++;fixed.resize(base);return;}
                if(depth==int(order.size())){
                    leaves++;maxpool=max(maxpool,int(live.count()));
#ifdef TRACK_SHORE_PRICES
                    // On completion, every mate of an original root row in the
                    // second star is known. The shared rows meet the first centre.
                    int donorLoss=0,firstLoss=0;std::array<unsigned char,20> losses{};
                    for(int h=D;h<int(fixed.size());h++){
                        unsigned dis=missedFirst[fixed[h]]; donorLoss+=(popcount(dis)>=12);
                        for(;dis;dis&=dis-1)++losses[countr_zero(dis)];
                    }
                    for(int h=0;h<D;h++)firstLoss+=losses[h]>=12;
                    for(int j=0;j<PartialMarkPrices::count;j++){
                        bound[j]-=6*(MATE_CAP-18)*firstLoss*(PartialMarkPrices::a[j]+PartialMarkPrices::b[j]);
                        if(bound[j]<priceFloor[j]){pruned++;fixed.resize(base);return;}
                    }
                    // mateCore recomputes the full global floor from the fixed
                    // and optional rows, so restore its unadjusted global cap.
                    bound[0]+=6*(MATE_CAP-18)*(firstLoss+donorLoss);
#endif
                    const int rawGlobal=bound[0]+6*max(0,forcedLoss-3);
                    if(localMate.possible(live,fixed,A,D,need,rawGlobal)&&capacity(live,fixed)
#ifdef ROOT_EDGE_SCORES
                         && edgeScores.unused(rowBound,free)
#endif
#ifdef RECIPROCAL_PRICES
                         && reciprocal.complete(H,u,mapping) && anchor16.full(fixed,D) && shared55.complete(H,u,mapping,q,firstWeight+secondWeight,firstSlice,qproj,commonVertex)
#endif
#ifdef MATE_CORE
                         && mateCore(live,fixed
#ifdef PARTIAL_PRICES
                                     ,rawGlobal
#endif
                                    ) && capacity(live,fixed)
#endif
#if defined(THIRD_STAR) && !defined(RELAX_LAST_DP)
                          && thirdCheck(fixed)
#endif
                      ){
                        vector<int> ext;scored++;
#ifdef FAST_COLORS
                        vector<int> ids;for(int j=0;j<int(A.size());j++)if(live[j]){ext.push_back(A[j]);ids.push_back(j);}
                        bool pass=fastColors(ext,ids,mapping,free,H,witness,false);
#ifdef ALT_ORDER
                        if(pass)pass=fastColors(ext,ids,mapping,free,H,witness,true);
#endif
#else
                        for(int j=0;j<int(A.size());j++)if(live[j])ext.push_back(A[j]);
                        bool pass=colors(fixed,ext);
#ifdef ALT_ORDER
                        if(pass){reverse(ext.begin(),ext.end());pass=colors(fixed,ext);}
#endif
#endif
#ifdef EXACT_TAIL
                        if(pass){
                            ExactTail tail;
                            pass=tail.possible(fixed,ext,need,ecap);
                        }
#endif
                        if(pass){
                            open++;
                            if(open<=5){
                                cout<<"candidate "<<q<<' '<<H.d<<' '<<need<<" fixed";
                                for(int t:fixed)cout<<' '<<t;cout<<" outside";for(int t:ext)cout<<' '<<t;cout<<'\n';
                            }
                        }
                    }
                }else{
                    int x=order[depth],minimage=0;
                    for(int j=0;j<depth;j++)if(equiv[x]>>order[j]&1)minimage=max(minimage,mapping[order[j]]);
#ifdef SECOND_ORBITS
                    for(int earlier=sourcePrior[x];earlier;earlier&=earlier-1)minimage=max(minimage,mapping[countr_zero(unsigned(earlier))]);
#endif
                    int allowed=free;
#ifdef ROOT_ORBITS
                    allowed=rootGroup.choices(free);
#endif
#ifdef THIRD_STAR
                    allowed&=constrainedImages[x];
#endif
#ifdef GENERAL_RECIPROCAL
                    allowed=reciprocal.restrict(allowed,x,labels,order,depth,mapping);
#endif
                    for(int a=allowed;a;a&=a-1){
                        int bit=a&-a;if(bit<=minimage)continue;
                        mapping[x]=bit;
#ifdef PARTIAL_PRICES
                        int y=countr_zero(unsigned(bit));Cost child=bound;
                        int delta=secondary.update(bindSteps[depth],mapping);if(delta<0)continue;
                        int extra=max(0,forcedLoss+delta-3)-max(0,forcedLoss-3);
                        bool costOK=true;for(int j=0;j<PartialMarkPrices::count;j++){
                            child[j]-=6*(PartialMarkPrices::a[j]*extra+PartialMarkPrices::c[j]*delta);
                            if(child[j]<priceFloor[j])costOK=false;
                        }
                        if(!costOK)continue;
                        if(!PartialMarkPrices::update(child,bestScore[y],coarseScore[x][y],priceFloor))continue;
#ifdef ROOT_EDGE_SCORES
                        bool passRow=edgeScores.bind(rowBound,y,x);
#ifdef SECOND_EDGE_SCORES
                        bool passSource=edgeScores.sourceBind(sourceBound,x,y);passRow=passRow&&passSource;
#endif
                        if(passRow)self(self,depth+1,free^bit,live,child,forcedLoss+delta);
                        edgeScores.bind(rowBound,y,x,-1);
#ifdef SECOND_EDGE_SCORES
                        edgeScores.sourceBind(sourceBound,x,y,-1);
#endif
#else
                        self(self,depth+1,free^bit,live,child,forcedLoss+delta);
#endif
#else
                        self(self,depth+1,free^bit,live);
#endif
                    }
                }
                fixed.resize(base);
            };
            visit(visit,0,full^p^q^actual,initial
#ifdef PARTIAL_PRICES
                  ,anchorUpper,shared55.totalLoss+secondary.earlyTotal
#endif
            );
        }
    }
    void solve(const Template& root,int index,int pt){
        shared55.load("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261127/single16/order55_board17/shared_pair19.txt","/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261202/sixteen/exact55.txt");
#ifdef SEGMENT_JOURNAL
        journal.begin();const char* other=getenv("SUNFLOWER_IMPORTED_SEGMENTS");assert(other);
        std::ifstream load(other);assert(load);int earlierRole,earlierTemplate;
        while(load>>earlierRole>>earlierTemplate)assert(imported.emplace(earlierRole,earlierTemplate).second);
        assert(load.eof());
#endif
#ifdef ROOT95_GATE
        rootedGate.load(root,N);
#endif
        D=root.d;ecap=(D==17?14:D==16?15:D);thresh=0;partner=0;
#ifdef SELECT_LABELS
        if(D>=19)ecap=16;
#ifdef UNIQUE_HIGH_SITE
        if(D>=17)ecap=16;
#endif
#ifdef GENERAL_RECIPROCAL
        reciprocal.load(ecap,D,weight(root.f));
#endif
        int deficit=D+(V-1)*ecap-4*N;
#ifdef THIRD_STAR
        // The caller chooses a maximum-weight point among all maximum-degree points.
        // The only presently supported cases have all degrees D or one site of degree D-1.
#ifdef UNIVERSAL_FLAGS
        assert(N==55&&V==18&&D==16&&minimumLower()==6&&minimumUpper()==12);
        lowerDegree=minimumLower();firstWeight=weight(root.f);
#ifdef ROOT_EDGE_SCORES
        edgeScores.load(lowerDegree,ecap);
#endif
        ifstream table("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261202/sixteen/exact55.txt");if(!table)throw runtime_error("missing marked-pair table");
        int kind,degree,w;unsigned long long key;set<int> processed;
        while(table>>kind>>key>>degree>>w)if(degree>=lowerDegree&&degree<=ecap){
#ifdef PARTIAL_PRICES
#ifndef ROLE_PRICES
            prices.add(kind,key,degree,w,ecap,D,firstWeight);
#endif
#endif
            if(kind==0){third.possible[key].push_back({degree,w});processed.insert(degree);}
            else third.coarse.insert(key);
        }
#ifdef GENERAL_FOUR
        assert(ecap==14);prices.loadFour("four14_bank.txt",ecap);
#elif defined(ROLE_PRICES)
        ifstream roles("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261202/sixteen/roles55.txt");if(!roles)throw runtime_error("missing two-mark donations");
        int vp,vq;while(roles>>kind>>key>>degree>>w>>vp>>vq)if(degree>=lowerDegree&&degree<=ecap){
            prices.add(kind,key,degree,w,ecap,D,firstWeight,vp,vq);
        }
#endif
        for(int r=lowerDegree;r<=ecap;r++)assert(processed.count(r));
#else
        assert(ecap==D && deficit>=0 && deficit<=1);
        lowerDegree=D-deficit;firstWeight=weight(root.f);
        third.build(all,lowerDegree,D);
#endif
#endif
        if(deficit<0){cout<<"degree sum impossible"<<endl;return;}
        vector<int> marked;
        vector<int> sizes(V),cdeg(V);
        for(int i:root.orbit)sizes[i]++;
        for(int r:root.f)for(int a:verts(r))cdeg[a]++;
        std::vector<std::vector<unsigned>> permitted(V,std::vector<unsigned>(all.size()));
        {std::ifstream pfile(getenv("SUNFLOWER_MARKED_PARTNERS"));assert(pfile);int coordinate,j,u;
            while(pfile>>coordinate>>j>>u){assert(coordinate>=0&&coordinate<17&&j>=0&&j<int(all.size())&&u>=0&&u<all[j].span);permitted[coordinate][j]|=1u<<u;}assert(pfile.eof());}
        rootframes.load();localMate.load();secondary.load();
        const char* refined=getenv("SUNFLOWER_REFINED_ROWS");assert(refined);std::ifstream data(refined);assert(data);
        int word,k,ceiling,num=0;while(data>>word>>k>>ceiling){assert(word>0&&word<(1<<17)&&pop(word)==4&&k==localMate.miss[word]&&ceiling<=localMate.cap[word]&&(ceiling==-1||ceiling>=k));
            ceiling=std::min(19,ceiling);secondary.rowLimit[word]=ceiling;localMate.cap[word]=std::max(0,ceiling);++num;}assert(data.eof()&&num==2380);
        const char* donor_file=getenv("SUNFLOWER_ROOT_COVER");
        if(!donor_file)throw runtime_error("missing root donor cover");
        ifstream cover(donor_file);assert(cover);
        int coordinate,donorDegree,donorWeight;thresh=7;partner=lowestPartner;
        while(cover>>coordinate>>donorDegree>>donorWeight){
            assert(find(root.roles.begin(),root.roles.end(),coordinate)!=root.roles.end());
            assert(cdeg[coordinate]>=1&&donorDegree>=lowestPartner&&donorDegree<=ecap);
            assert(donor.required.emplace(coordinate,donorDegree,donorWeight).second);
            thresh=min(thresh,cdeg[coordinate]);
        }
        if(!cover.eof()||donor.required.empty())throw runtime_error("invalid root donor cover");
        for(auto k:rootframes.donor)assert(donor.required.count(k));
        donor.required=rootframes.donor;
        marked=root.roles;
#ifdef DONOR_SELECTION
        if(pt==-2){
            cout<<"donor diagnostic at degree "<<partner<<'\n';
            for(int i:marked){
                int cases=0;for(const auto& k:donor.required)cases+=get<0>(k)==i;
                cout<<i<<" codegree "<<cdeg[i]<<" groups "<<cases<<'\n';
            }
            return;
        }
#endif
        for(int i:marked){
#else
        for(int e=(V==14?16:14);e<=(V==14?16:ecap);e++)for(int k=3;k<=6;k++){
            int bound=D;for(int i=0;i<V-1;i++){
                int c=0;for(int t:root.f)c+=t>>i&1;
                bound+=c>=k?e-1:ecap;
            }
            if(bound<4*N){thresh=k;partner=e;}
        }
        assert(thresh>0);
        for(int i:root.roles){
            int c=0;for(int t:root.f)c+=t>>i&1;
            if(c<thresh)continue;
#endif
            if(pt!=-1&&i!=pt)continue;
#ifdef DONOR_SELECTION
            auto firstCase=donor.required.lower_bound({i,0,0});
            if(firstCase==donor.required.end()||std::get<0>(*firstCase)!=i)continue;
#endif
            question(root.f,i);
            for(const Template& h:all)if(h.d>=partner&&h.d<=ecap&&h.span<=V-1){
                if(debugTemplate>=0&&int(&h-all.data())!=debugTemplate)continue;
#ifdef DONOR_SELECTION
                if(!donor.required.count({i,h.d,DonorSelection::weight(h)}))continue;
#endif
#ifdef TRACE_LARGE_TAILS
                std::cerr<<"root label "<<i<<" donor index "<<(&h-all.data())<<" leaves "<<leaves<<" scored "<<scored<<'\n';
#endif
#ifdef SEGMENT_JOURNAL
                int hindex=int(&h-all.data());SegmentJournal::Counts old{};
                if(imported.erase({i,hindex}))continue;
                if(journal.take(i,hindex,old)){
                    compatible+=old[0];pruned+=old[1];leaves+=old[2];scored+=old[3];open+=old[4];maxpool=std::max(maxpool,int(old[5]));
                    continue;
                }
                old={compatible,pruned,leaves,scored,open,maxpool};
#endif
                for(int u:h.roles)if(permitted[i][&h-all.data()]>>u&1)match(h,u);
#ifdef SEGMENT_JOURNAL
                journal.save(i,hindex,{compatible-old[0],pruned-old[1],leaves-old[2],scored-old[3],open-old[4],maxpool});
#endif
            }
        }
#ifdef SEGMENT_JOURNAL
        assert(imported.empty());if(!journal.prior.empty())throw std::runtime_error("unexpected checkpoint branch");
#endif
        if(debugTemplate>=0){
            cout<<"partial donor template "<<debugTemplate<<" alignments "<<compatible<<" pruned "<<pruned<<" leaves "<<leaves<<" colored "<<scored<<" open "<<open<<endl;
            return;
        }
        cout<<"result "<<N<<' '<<D<<' '<<index<<' '<<pt<<" threshold "<<thresh<<" alignments "<<compatible<<" pruned "<<pruned<<" leaves "<<leaves<<" colored "<<scored<<" open "<<open<<" peak pool "<<maxpool<<endl;
    }
};
int main(int argc,char**argv){
    if(argc!=5&&argc!=6)return 2;int n=stoi(argv[1]),d=stoi(argv[2]),index=stoi(argv[3]),pt=stoi(argv[4]);
    ifstream in(lowestPartner<12?"all_links.txt":V==14?"pair14_links.txt":V==15?"pair15_links.txt":"pairwide_links.txt");if(!in)return 3;string line;vector<Template> roots;
    while(getline(in,line)){
        istringstream row(line);Template h;row>>h.d;int t,used=0;while(row>>t){h.f.push_back(t);used|=t;}
        h.span=bit_width(unsigned(used));assert(int(h.f.size())==h.d);
        if(h.span<V && h.d>=lowestPartner && h.d<=d)h.roles=representatives(h);
        all.push_back(h);if(h.d==d)roots.push_back(h);
    }
    if(roots.at(index).span>V-1){cout<<"outside board\n";return 0;}
    static Search s;s.N=n;if(argc==6)s.debugTemplate=stoi(argv[5]);s.solve(roots.at(index),index,pt);
}
