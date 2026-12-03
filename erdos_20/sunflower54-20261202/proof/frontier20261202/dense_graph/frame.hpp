// Exact extension of a fixed row family within a prescribed pool of four-sets.
struct ExactTail {
    std::vector<int> fixed, pool;
    std::vector<Bits> together;
    long long nodes=0;
    int cap;
#ifdef FAST_TAIL_COUNTS
    static constexpr int singles=V,pairs=V*(V-1)/2,slots=singles+pairs+V*(V-1)*(V-2)/6;
    struct Subsets {
        std::array<std::array<unsigned short,14>,full+1> sub{};
        Subsets(){
            std::array<int,full+1> id{};int count=0;
            for(int k=1;k<=3;k++)for(int s=1;s<=full;s++)if(pop(s)==k)id[s]=count++;
            assert(count==slots);
            for(int r=1;r<=full;r++)if(pop(r)==4){
                int j=0;for(int s=(r-1)&r;s;s=(s-1)&r)sub[r][j++]=id[s];assert(j==14);
            }
        }
    };
    static const Subsets& lookup(){static const Subsets table;return table;}
    std::array<unsigned char,slots> occupancy{};
#ifdef DYNAMIC_TAIL
    std::array<Bits,slots> bearing;
    int limit(int slot) const{return slot<singles?cap:slot<singles+pairs?6:2;}
    bool degreeRoom(Bits const& rem,int need) const {
        int total=0;
        for(int s=0;s<singles;s++)total+=std::min({need,std::max(0,cap-occupancy[s]),int((bearing[s]&rem).count())});
        return total>=4*need;
    }
    std::vector<std::pair<int,int>> strengthen(int r,const Bits& rem){
        std::array<std::vector<int>,16> classes;
        std::array<int,4> vertex{};int v=0;
        for(int t=r;t;t&=t-1)vertex[v++]=std::countr_zero(unsigned(t));
        for(auto j=rem._Find_first();j<columns;j=rem._Find_next(j)){
            int tag=0;for(int k=0;k<4;k++)tag|=((pool[j]>>vertex[k])&1)<<k;classes[tag].push_back(j);
        }
        std::vector<std::pair<int,int>> drops;
        for(auto& c:classes)for(int a=0;a<int(c.size());a++)for(int b=0;b<a;b++){
            int i=c[a],j=c[b];
            if(together[i][j]&&!(pool[i]&pool[j]&~r)){
                together[i].reset(j);together[j].reset(i);drops.emplace_back(i,j);
            }
        }
        return drops;
    }
#endif
    int initialCount=0;
    struct FixedWitness {
        static constexpr int chunks=(V+5)/6;
        std::array<std::array<unsigned long long,64>,chunks> contain{},avoid{};
        explicit FixedWitness(const std::vector<int>& f){
            assert(f.size()<64);
            for(int k=0;k<chunks;k++){
                unsigned long long hits[6]{};
                for(int i=0;i<int(f.size());i++)for(int j=0;j<6;j++)if(f[i]&(1<<(6*k+j)))hits[j]|=1ull<<i;
                contain[k][0]=avoid[k][0]=(1ull<<f.size())-1;
                for(int m=1;m<64;m++){
                    int pos=std::countr_zero(unsigned(m)),rest=m&(m-1);
                    contain[k][m]=contain[k][rest]&hits[pos];avoid[k][m]=avoid[k][rest]&~hits[pos];
                }
            }
        }
        bool clash(int a,int b) const {
            int common=a&b,diff=a^b;unsigned long long ok=~0ull;
            for(int k=0;k<chunks;k++){ok&=contain[k][common&63]&avoid[k][diff&63];common>>=6;diff>>=6;}
            return ok!=0;
        }
    };
    void change(int r,int delta){for(auto s:lookup().sub[r])occupancy[s]+=delta;}
#endif
    bool room(int row) const {
#ifdef FAST_TAIL_COUNTS
        for(auto i:lookup().sub[row])if(occupancy[i]>=(i<singles?cap:i<singles+pairs?6:2))return false;
#else
        for(int part=row;part;part=(part-1)&row){
            const int k=pop(part);
            const int limit=k==1?cap:k==2?6:k==3?2:1;
            int used=0;
            for(int t:fixed) if((t&part)==part && ++used>=limit)return false;
        }
#endif
        return true;
    }
    std::vector<Bits> hits;
    std::vector<int> mandatoryIds;
    std::vector<int> graphDeficit;
    bool tighten(Bits& poolBits,int wanted) const {
        for(auto h:mandatoryIds){
            int need=(h==0?18:19)-graphDeficit[h];
            int meets=int((poolBits&hits[h]).count()),misses=int(poolBits.count())-meets;
            if(need<0||need>wanted||need>misses||wanted-need>meets)return false;
            if(!need)poolBits&=hits[h];else if(need==wanted)poolBits&=~hits[h];
        }
        return int(poolBits.count())>=wanted;
    }
    bool search(Bits available,int required){
        ++nodes;
#ifdef TRACE_LARGE_TAILS
        if((nodes&((1ll<<18)-1))==0)std::cerr<<"tail "<<nodes<<" required "<<required<<" pool "<<pool.size()<<'\n';
#endif
        if(!tighten(available,required))return false;
        if(!required)return true;
        if(int(available.count())<required)return false;
        // Any pair within one color class is incompatible via a mandatory row.
        std::vector<int> seq,colors;
        Bits todo=available;
        for(int color=1;todo.any();++color){
            Bits block=todo;
            while(block.any()){
                auto i=block._Find_first();
                seq.push_back(i);colors.push_back(color);
                todo.reset(i);block.reset(i);block&=~together[i];
            }
        }
        for(int k=int(seq.size())-1;k>=0;--k){
            if(colors[k]<required)return false;
            int i=seq[k],r=pool[i];available.reset(i);
            if(!room(r))continue;
            Bits rem=available&together[i];
#ifdef DYNAMIC_TAIL
            for(auto s:lookup().sub[r])if(occupancy[s]+1>=limit(s))rem&=~bearing[s];
#endif
            if(int(rem.count())<required-1)continue;
            // Earlier selected rows, including exterior rows, act as additional
            // sunflower witnesses for the newly selected r and a future t.
#ifndef DYNAMIC_TAIL
            for(auto j=rem._Find_first();j<columns;j=rem._Find_next(j)){
#ifdef FAST_TAIL_COUNTS
                for(int a=initialCount;a<int(fixed.size());a++)if(sf(fixed[a],r,pool[j])){rem.reset(j);break;}
#else
                for(int a:fixed)if(sf(a,r,pool[j])){rem.reset(j);break;}
#endif
            }
#endif
            if(int(rem.count())<required-1)continue;
            int id=initialCount+i;
            mandatoryIds.push_back(id);
            for(auto h:mandatoryIds)if(h!=id && !hits[h].test(i))++graphDeficit[h];
            graphDeficit[id]=0;for(int j=0;j<int(fixed.size());j++)graphDeficit[id]+=!(fixed[j]&r);
            fixed.push_back(r);
#ifdef FAST_TAIL_COUNTS
            change(r,1);
#endif
#ifdef DYNAMIC_TAIL
            if(degreeRoom(rem,required-1)){
                auto drops=strengthen(r,rem);
                if(search(rem,required-1))return true;
                for(auto [a,b]:drops){together[a].set(b);together[b].set(a);}
            }
#else
            if(search(rem,required-1))return true;
#endif
#ifdef FAST_TAIL_COUNTS
            change(r,-1);
#endif
            fixed.pop_back();mandatoryIds.pop_back();
            for(auto h:mandatoryIds)if(!hits[h].test(i))--graphDeficit[h];
        }
        return false;
    }
    bool possible(const std::vector<int>& rows,const std::vector<int>& outside,int required,int maxDegree){
        fixed=rows;cap=maxDegree;pool.clear();
#ifdef FAST_TAIL_COUNTS
        occupancy.fill(0);for(int r:fixed)change(r,1);initialCount=int(fixed.size());
#endif
        for(int r:outside)if(room(r))pool.push_back(r);
        if(int(pool.size())<required)return false;
        together.assign(pool.size(),Bits());
#ifdef DYNAMIC_TAIL
        bearing.fill(Bits());
#endif
#ifdef FAST_TAIL_COUNTS
        FixedWitness witnesses(fixed);
#endif
        Bits avail;
        for(int i=0;i<int(pool.size());++i){
            avail.set(i);
#ifdef DYNAMIC_TAIL
            for(auto s:lookup().sub[pool[i]])bearing[s].set(i);
#endif
            for(int j=0;j<i;j++){
#ifdef FAST_TAIL_COUNTS
                bool ok=!witnesses.clash(pool[i],pool[j]);
#else
                bool ok=true;for(int a:fixed)if(sf(a,pool[i],pool[j])){ok=false;break;}
#endif
                if(ok){together[i].set(j);together[j].set(i);}
            }
        }
        std::vector<int> allRows=fixed;allRows.insert(allRows.end(),pool.begin(),pool.end());
        hits.resize(allRows.size());graphDeficit.resize(allRows.size());
        for(int h=0;h<int(allRows.size());h++){
            for(int i=0;i<int(pool.size());i++)if(allRows[h]&pool[i])hits[h].set(i);
            if(h<int(fixed.size())){mandatoryIds.push_back(h);for(int r:fixed)graphDeficit[h]+=!(r&allRows[h]);}
        }
        return search(avail,required);
    }
};
