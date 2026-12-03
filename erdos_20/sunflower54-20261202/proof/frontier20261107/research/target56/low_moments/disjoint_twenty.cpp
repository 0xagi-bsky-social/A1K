// A cover of all possible core-using rows meeting an actual disjoint anchor.
#define main intersecting_driver
#include "intersecting_extensions.cpp"
#undef main
#include <cstdlib>

using Coverage = std::map<Mask, unsigned>;
bool ambient = false;
bool strong_anchor = false;
bool adaptive = false;
Mask base_core;
int ambient_size=57;
int max_point_degree=20;
int singleton_cap=10;
int exterior_points=32;
int exterior_fibre_cap(int k) {
    if(exterior_points>=10) return 20;
    int choose=1, r=4-k;
    if(exterior_points<r)return 0;
    for(int i=0;i<r;++i)choose=choose*(exterior_points-i)/(i+1);
    return std::min(choose,20);
}
bool split_empty=false;
bool empty_forbidden=false;
int empty_fibre=-1;

Family legal_traces(const Family &base, Mask core_mask, int support) {
    Family traces;
    auto insert = [&](Mask u) {
        if (!(u & core_mask)) return;
        for (size_t i=0;i<base.size();++i) {
            if (u==base[i]) return;
            for(size_t j=0;j<i;++j) if(sunflower(u,base[i],base[j])) return;
        }
        traces.push_back(u);
    };
    for (int a = 0; a < support; ++a)
        for (int b = -1; b < a; ++b)
            for (int c = -1; c < b || (b == -1 && c == -1); ++c) {
                Mask u = 1u<<a;
                if (b >= 0) u |= 1u<<b;
                if (c >= 0) u |= 1u<<c;
                insert(u);
                if(ambient) for(int d=0;d<c;++d) insert(u|(1u<<d));
            }
    return traces;
}

int core_row_cap(const Family &base, Mask required, const Family &all_traces, bool all_rows=true,
                 bool direct=false) {
    Family traces;
    for(Mask u:all_traces) if(direct || (u&required)) traces.push_back(u);
    int used_capacity = 0;
    int limit = ambient_size-((ambient || strong_anchor) ? 41 : 48);
    if(ambient && all_rows) for(Mask b:base) if(!(b&required)) ++limit;
    if(direct) limit=ambient_size-1-static_cast<int>(base.size())-std::max(0,empty_fibre);
    while (!traces.empty() && used_capacity <= limit) {
        Coverage counts;
        std::map<Mask,Mask> common_hit;
        for (Mask u : traces) {
            Mask hit=0;
            if(ambient || strong_anchor) for(size_t i=0;i<base.size();++i)
                if(base[i]&u) hit|=1u<<i;
            for (Mask sub=u; sub; sub=(sub-1)&u) {
                ++counts[sub];
                if(ambient || strong_anchor) {
                    auto where=common_hit.emplace(sub,hit);
                    where.first->second&=hit;
                }
            }
            if(adaptive) for(size_t i=0;i<base.size();++i) if(!(hit&(1u<<i))) {
                Mask key=(1u<<31)|static_cast<Mask>(i);
                ++counts[key];
                common_hit.emplace(key,hit).first->second&=hit;
            }
            if(adaptive) {
                Mask key=(1u<<30)|u;
                ++counts[key];common_hit.emplace(key,hit);
            }
            if(empty_fibre>0 && __builtin_popcount(u)==3) ++counts[1u<<29];
        }
        Mask best = 0;
        unsigned best_cost = 1, best_count = 0;
        for (auto [sub,count] : counts) {
            unsigned k = __builtin_popcount(sub);
            unsigned cap=20;
            if(sub==(1u<<29)) {
                int common=empty_fibre==1 ? 4 : empty_fibre==2 ? 3 : empty_fibre<=6 ? 2 : 1;
                cap=static_cast<unsigned>(common*std::max(0,max_point_degree-empty_fibre));
            } else if(sub&(1u<<30)) {
                Mask u=sub&0x3fffffffu;
                unsigned rank=__builtin_popcount(u);
                bool contained=std::any_of(base.begin(),base.end(),[&](Mask b){return (b&u)==u;});
                const unsigned general[5]={20,20,6,2,1};
                const unsigned inter[5]={20u,static_cast<unsigned>(singleton_cap),3u,1u,1u};
                cap=std::min((contained ? inter : general)[rank],static_cast<unsigned>(exterior_fibre_cap(rank)));
            } else if(!(sub>>31)) {
                cap = k==1 ? static_cast<unsigned>(max_point_degree) : k==2 ? 6 : k==3 ? 2 : 1;
                for (Mask b : base) if ((b & sub) == sub) --cap;
            }
            if((ambient || strong_anchor) && sub!=(1u<<29))
                cap=std::min(cap,20u-static_cast<unsigned>(__builtin_popcount(common_hit.at(sub))));
            if(empty_fibre>=0 && sub!=(1u<<29))
                cap=std::min(cap,20u-static_cast<unsigned>(empty_fibre));
            if (!best || cap*best_count < best_cost*count) {
                best = sub; best_cost = cap; best_count = count;
            }
        }
        used_capacity += static_cast<int>(best_cost);
        traces.erase(std::remove_if(traces.begin(),traces.end(),
                                    [&](Mask u){return (best>>31) ? !(u&base[best&0x7fffffffu])
                                                      : best==(1u<<29) ? __builtin_popcount(u)==3
                                                      : (best&(1u<<30)) ? u==(best&0x3fffffffu)
                                                                 : (u&best)==best;}),traces.end());
    }
    return used_capacity-limit;
}

std::vector<Mask> permitted_masks(const Family &base, int core) {
    Mask all=(1u<<core)-1;
    std::vector<Mask> out;
    for(Mask chosen=1;chosen<=all;++chosen) {
        bool redundant=std::any_of(out.begin(),out.end(),[&](Mask u){return (u&chosen)==u;});
        if(redundant) continue;
        Mask available = all ^ chosen;
        bool valid=true;
        for(Mask z=available;;z=(z-1)&available) {
            int cost=__builtin_popcount(z);
            for(Mask row:base) if(!(row&z)) ++cost;
            if(cost<=(ambient?8:6)) {valid=false;break;}
            if(!z) break;
        }
        if(valid) out.push_back(chosen);
    }
    return out;
}

#include "small_trace_cover.hpp"

bool allowed(const Family &family, const std::vector<Mask> &masks, const Family &traces) {
    if(max_point_degree<20) {
        std::array<int,32> degrees{};
        for(Mask a:family) for(Mask x=a;x;x&=x-1) if(++degrees[__builtin_ctz(x)]>max_point_degree)
            return false;
    }
    for(Mask u:masks) if(core_row_cap(family,u,traces)<=0) return false;
    if(!adaptive || family.size()<15) return true;
    Family labels,misses;
    for(Mask u:traces) {
        Mask miss=0;
        for(size_t i=0;i<family.size();++i) if(!(u&family[i])) miss|=1u<<i;
        if((!miss && family.size()==20) || !exterior_fibre_cap(__builtin_popcount(u))) continue;
        labels.push_back(u);misses.push_back(miss);
    }
    if(exterior_points<10) {
        std::array<int,5> caps{};
        for(Mask u:labels) {
            int k=__builtin_popcount(u);
            int fibre=exterior_fibre_cap(k);
            if(k==1) fibre=std::min(fibre,singleton_cap);
            if(k==2) fibre=std::min(fibre,6);
            if(k==3) fibre=std::min(fibre,2);
            if(k==4) fibre=1;
            caps[k]+=fibre;
        }
        int capacity=exterior_points*max_point_degree;
        int count=caps[4];
        for(int k=3;k>=0;--k) {
            int use=std::min(caps[k],capacity/(4-k));
            count+=use;capacity-=use*(4-k);
        }
        if(static_cast<int>(family.size())+count<ambient_size)return false;
    }
    if(core_row_cap(family,0,labels,false,true)<=0) return false;
    if(split_empty && family.size()==20) {
        bool survives=false;
        Family nonempty,proper;
        for(Mask u:labels) if(u) {
            nonempty.push_back(u);
            if(__builtin_popcount(u)<4) proper.push_back(u);
        }
        int max_empty=empty_forbidden?0:20;
        for(empty_fibre=0;empty_fibre<=max_empty && !survives;++empty_fibre) {
            const Family &domain=empty_fibre ? proper : nonempty;
            survives=core_row_cap(family,0,domain,false,true)>0;
            if(survives && std::getenv("SPINE_EXACT_COVER"))
                survives=!small_cover(family,domain,empty_fibre);
        }
        empty_fibre=-1;
        if(!survives) return false;
    }
    std::vector<bool> conflicts(base_core+1,false);
    for(size_t i=0;i<labels.size();++i) for(size_t j=0;j<i;++j)
        if(!(labels[i]&labels[j]) && !(misses[i]&misses[j]))
            conflicts[(labels[i]|labels[j])&base_core]=true;
    if(conflicts[0]) return true;
    std::vector<Mask> edges;
    for(Mask v=1;v<=base_core;++v) if(conflicts[v]) edges.push_back(v);
    Family seen;
    for(Mask c=0;c<=base_core;++c) {
        if(std::any_of(seen.begin(),seen.end(),[&](Mask p){return (p&c)==p;})) continue;
        if(std::any_of(edges.begin(),edges.end(),[&](Mask e){return !(e&c);})) continue;
        seen.push_back(c);
        if(core_row_cap(family,c,labels,false)<=0) return false;
    }
    return true;
}

bool remaining_twenty(const Family &pool, Family &family, const std::vector<Mask> &masks,
                      const Family &traces, Mask unseparated, bool twins) {
    const int need=20-static_cast<int>(family.size());
    if (need==0) return allowed(family, masks, traces);
    if (static_cast<int>(pool.size())<need) return false;
    for (size_t i=need-1;i<pool.size();++i) {
        Mask v=pool[i];
        Mask lower_members=v&unseparated;
        Mask upper_members=(v>>1)&unseparated;
        if(twins && (lower_members & ~upper_members)) continue;
        Family next;
        for(size_t j=0;j<i;++j) {
            Mask w=pool[j];
            if((w&v) && std::none_of(family.begin(),family.end(),
                                      [&](Mask c){return sunflower(w,v,c);})) next.push_back(w);
        }
        if(static_cast<int>(next.size())<need-1) continue;
        Family remaining_traces;
        for(Mask u:traces)
            if(u!=v && std::none_of(family.begin(),family.end(),[&](Mask c){return sunflower(c,v,u);}))
                remaining_traces.push_back(u);
        family.push_back(v);
        if(need>2) {
            Family probe=family;
            if(!has_extension(next,probe,need-1)) {
                family.pop_back();continue;
            }
        }
        if((need==1 || allowed(family,masks,remaining_traces))
           && remaining_twenty(next,family,masks,remaining_traces,
                               unseparated & ~(lower_members^upper_members),twins)) return true;
        family.pop_back();
    }
    return false;
}

#ifndef DISJOINT_TWENTY_LIB
int main(int argc,char **argv) {
    if (argc != 2 && argc != 3) return 2;
    int threshold = std::stoi(argv[1]);
    if(std::getenv("SPINE_AMBIENT_SIZE")) ambient_size=std::stoi(std::getenv("SPINE_AMBIENT_SIZE"));
    if(ambient_size<55 || ambient_size>57) return 2;
    if(std::getenv("SPINE_DEGREE18")) {if(ambient_size!=57)return 2;max_point_degree=18;}
    if(std::getenv("SPINE_DEGREE16")) {if(ambient_size!=57)return 2;max_point_degree=16;singleton_cap=8;}
    split_empty=std::getenv("SPINE_EMPTY_SPLIT")!=nullptr;
    int upper = std::getenv("SPINE_MAX_SUPPORT") ? std::stoi(std::getenv("SPINE_MAX_SUPPORT")) : 26;
    bool extend_all = argc==3;
    std::string mode=extend_all ? argv[2] : "base";
    adaptive=mode=="adaptive";
    ambient=mode=="ambient" || mode=="ambient-simple" || adaptive;
    strong_anchor=mode=="strong";
    bool twins=mode=="twins" || mode=="ambient" || strong_anchor || adaptive;
    std::map<int,std::array<int,4>> tally;
    int m, model=0;
    while (std::cin >> m) {
        ++model;
        Family link(m); Mask used=0;
        for(Mask &t : link) {if(!(std::cin>>t)) return 2; used|=t;}
        int core = __builtin_popcount(used);
        if(used != (1u<<core)-1) return 2;
        base_core=used;
        for(int mask=0;mask<(1<<m);++mask) {
            int support = core+m+__builtin_popcount(static_cast<unsigned>(mask));
            if(support<threshold || support>upper) continue;
            exterior_points=(std::getenv("SPINE_SUPPORT21") && ambient_size==57) ? 21-support : 32;
            empty_forbidden=std::getenv("SPINE_NO_EMPTY") && ambient_size==57 && support>=17;
            Family base;
            int leaf=core;Mask unseparated=0;
            for(int i=0;i<m;++i) {
                if(mask&(1<<i)) unseparated|=1u<<leaf;
                base.push_back(link[i]|(1u<<leaf++));
                if(mask&(1<<i)) base.push_back(link[i]|(1u<<leaf++));
            }
            if(base.size()<7 && !adaptive) return 2;
            auto &out=tally[support];++out[0];
            auto masks=mode=="fullcore" ? Family{static_cast<Mask>((1<<core)-1)}
                                       : permitted_masks(base,core);
            auto traces=legal_traces(base,adaptive ? (1u<<support)-1 : used,support);
            if(adaptive && !empty_forbidden) traces.push_back(0);
            if(!allowed(base,masks,traces)) {++out[1];continue;}
            auto pool=candidates(base,support);
            Family test_family=base;
            if(extend_all && !has_extension(pool,test_family,20-static_cast<int>(base.size()))) {
                ++out[2];continue;
            }
            if(extend_all ? remaining_twenty(pool,base,masks,traces,unseparated,twins)
                          : has_extension(pool,base,20-static_cast<int>(base.size()))) {
                if(support>=21)
                    std::cerr<<support<<" core "<<core<<" model "<<m<<" doubled "<<mask
                             <<" rows";
                if(support>=21) {
                    for(Mask r:link) std::cerr<<' '<<r;
                    std::cerr<<" remaining_budget_over9\n";
                }
                if(std::getenv("SPINE_EXAMPLES")) {
                    std::cerr<<"H "<<support<<' '<<base.size();
                    for(Mask a:base)std::cerr<<' '<<a;
                    std::cerr<<'\n';
                }
                ++out[3];
            } else ++out[2];
        }
        if(std::getenv("SPINE_PROGRESS")) std::cerr<<"completed_model "<<model<<" rows "<<m<<'\n';
    }
    for(auto [n,c]:tally)
        std::cout<<n<<" boards "<<c[0]<<" initial_core_exclusions "<<c[1]
                 <<(extend_all ? " no_uncovered_intersecting20 " : " no_intersecting20 ")
                 <<c[2]<<" remaining "<<c[3]<<'\n';
    return 0;
}
#endif
