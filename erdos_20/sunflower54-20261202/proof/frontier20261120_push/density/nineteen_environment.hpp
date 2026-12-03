#pragma once
#include "shore_environment.hpp"
#include "nineteen_caps.hpp"
#include "shore_signature_price.hpp"
#include "nineteen_root_fibres.hpp"

// Nineteen neighbors H of one member R. True red outsiders meet every h.
// An intersecting subfamily has size at most 20, hence at most two are red
// and, if two exist, they are disjoint.
struct NineteenEnvironment {
    ShoreEnvironment pool;
    int degree_cap;
    bool root_fibres=false;
    bool propagate=false;
    bool flow=false;
    int ground_cap=16;
    std::vector<Mask> forbidden_future;
    int board;
    const NineteenCaps* local_caps=nullptr;
    const ShoreSignaturePrice* prices=nullptr;
    using Set=ShoreEnvironment::Set;
    typedef std::vector<Mask> Masks;
    NineteenEnvironment(const Masks& ext,const Masks& K,Mask r,int cap,int b):
        pool(ext,K,r,cap-int(K.size())),degree_cap(cap),board(b) {
        pool.baseline &= pool.trace(((1u<<13)-1)^((1u<<b)-1),0);
        pool.packing=true;
        pool.exact_graph=true;
    }
    bool impossible(const Masks& chosen,const Masks& future,int left,bool complete) {
        if(prices && prices->impossible(pool.star,chosen,board,degree_cap))return true;
        forbidden_future.clear();
        std::array<int,18> upper_by_site{};upper_by_site.fill(16);upper_by_site[17]=degree_cap;
        if(local_caps){
            upper_by_site=local_caps->upper(pool.star,chosen,board,degree_cap,complete);
            for(int& d:upper_by_site)d=std::min(d,ground_cap);
            int incidence=std::min(15,degree_cap),bonus=degree_cap==16;
            for(int i=0;i<board;i++){
                if(!upper_by_site[i])return true;
                incidence+=std::min(15,upper_by_site[i]);bonus|=upper_by_site[i]==16;
            }
            // A nineteen-root meets 37 other rows. With e double traces
            // and T triples, its four ground degrees total 41+e+2T<=57.
            if(incidence+bonus<171)return true;
        }
        Masks fixed{pool.root};
        for(Mask z:pool.star)fixed.push_back(z|(1u<<17));
        fixed.insert(fixed.end(),chosen.begin(),chosen.end());
        Set available=pool.baseline,miss;
        for(Mask z:pool.star)miss|=pool.trace(z,0);
        for(Mask a:chosen){available&=pool.one(a);miss|=pool.trace(a,0);}
        for(Mask a:future)miss|=pool.trace(a,0);
        for(size_t i=0;i<chosen.size();i++)for(size_t j=0;j<i;j++)
            available&=~pool.trace(chosen[i]|chosen[j],chosen[i]&chosen[j]);
        if(propagate && chosen.size()>=2){
            // Any actual outsider has at least thirteen disjoint mates among
            // the marked rows, unchosen shore rows, hidden center rows and
            // the other available outsiders. A deletion preserves every
            // solution because only an upper bound on these classes is used.
            if(available.count()<=230){
                for(int iteration=0;iteration<3;iteration++){
                    Set remove;
                    for(auto j=available._Find_first();j<pool.Count;j=available._Find_next(j)){
                        Mask x=pool.exterior[j];int upper=pool.hidden;
                        for(Mask z:fixed)upper+=!(x&z);
                        int field=0;for(Mask z:future)field+=!(x&z);
                        auto empty=available&pool.trace(x,0);
                        if(upper+std::min(left,field)+int(empty.count())<13)remove.set(j);
                    }
                    if(remove.none())break;available&=~remove;
                }
            }
            unsigned saturated=local_caps?local_caps->saturated(pool.star,chosen,board):0;
            for(Mask y:future){
                if(y&saturated){forbidden_future.push_back(y);continue;}
                int cap=1+pool.hidden+int((available&pool.trace(y,0)).count());
                // All nineteen chosen shore members intersect y.
                // At most nineteen disjoint mates also forces nineteen
                // of the thirty-seven outsiders to meet a shore row.
                int hit=pool.hidden+int((available&~pool.trace(y,0)).count());
                if(cap<13||hit<19)forbidden_future.push_back(y);
            }
            if(int(future.size()-forbidden_future.size())<left)return true;
        }
        const Set guaranteed_red=available & ~miss;
        Mask used_shore=0;for(Mask x:fixed)if(x!=pool.root)used_shore|=x;
        int used=std::popcount(used_shore);
        int cross_floor=ground_cap==14?(used>=13?297:296):(flow?(used>=13?255:(used==12?251:249)):247);
        if(flow&&chosen.size()>=2&&nineteen_flow_deficit(pool,available,fixed,future,left,cross_floor))return true;
        const int demand=37-pool.hidden;
        if(root_fibres && chosen.size()>=3 && nineteen_root_capacity(pool,available,fixed,pool.hidden))return true;
        if((available&miss).count()+std::min<size_t>(2,guaranteed_red.count())<size_t(demand))return true;
        if(available.count()<=size_t(demand+25)&&pool.pack_upper(available,demand,fixed,false)<demand)return true;
        if(available.count()<=size_t(demand+12)&&!pool.can_complete_pool(available,demand,fixed,false))return true;
        int crossing=19*left;
        std::array<int,18> occ{};
        for(Mask a:fixed)for(Mask z=a;z;z&=z-1)occ[std::countr_zero(z)]++;
        if(propagate){
            for(int i=0;i<17;i++){
                Mask b=1u<<i;int later=0;
                for(Mask h:future)later+=bool(h&b);
                upper_by_site[i]=std::min(upper_by_site[i],occ[i]+pool.hidden+std::min(later,left)+
                    int((available&pool.trace(b,b)).count()));
            }
            int sum=std::min(15,degree_cap);
            int bonus=degree_cap==16;
            for(int i=0;i<board;i++){
                sum+=std::min(15,upper_by_site[i]);bonus|=upper_by_site[i]==16;
                if(occ[i]&&upper_by_site[i]<7)return true;
            }
            if(sum+bonus<171)return true;
            for(Mask a:fixed){
                for(Mask t=a;t;t=(t-1)&a){
                    int n=std::popcount(t);
                    if(n!=2&&n!=3)continue;
                    int cap=0;for(Mask z=t;z;z&=z-1)cap+=upper_by_site[std::countr_zero(z)];
                    for(Mask h:fixed)cap-=std::max(0,std::popcount(h&t)-1);
                    if(cap<(n==2?19:30))return true;
                }
            }
        }
        for(Mask a:fixed){
            int before=0,T=0,overlap=0;std::array<int,18> singleton{};
            for(Mask q:fixed){
                Mask z=a&q;
                before+=z==0;T+=std::popcount(z)==3;overlap+=std::popcount(z)>=2;
                if(std::has_single_bit(z))++singleton[std::countr_zero(z)];
            }
            if(overlap>13||before>19)return true;
            int terms=0,bonus=0;
            for(Mask z=a;z;z&=z-1){
                int i=std::countr_zero(z);
                int cap=upper_by_site[i];
                int sum=cap+std::min(8,singleton[i]+cap-occ[i]);
                terms+=std::min(23,sum);bonus|=sum>=24;
            }
            int floor=std::max(13,(116+T-terms-bonus+1)/2);
            bool shore=a!=pool.root;
            int credit=before+(shore&&!(a&(1u<<17))?pool.hidden:0);
            if(!shore)credit+=left;
            auto q=available&pool.trace(a&~(1u<<17),0);
            if(propagate && shore){
                auto hit=available & ~q;
                if(pool.hidden+int(hit.count())<19)return true;
                int site_room=0;for(Mask z=a;z;z&=z-1){int x=std::countr_zero(z);site_room+=upper_by_site[x]-occ[x];}
                // Each unchosen H row uses at least one of these slots.
                if(site_room-left<19)return true;
                if(chosen.size()>=3){
                    Mask actual=a&~(1u<<17);int fibre_room=0;
                    const int fibre_limit[]={19,8,3,1};
                    for(Mask t=actual;t;t=(t-1)&actual){
                        if(t==a)continue;int already=0;
                        for(Mask z:fixed)already+=z!=a&&(a&z)==t;
                        int cap=fibre_limit[std::popcount(t)]-already;
                        if(cap<0)return true;
                        fibre_room+=std::min(cap,int((hit&pool.trace(actual,t)).count()));
                    }
                    if(fibre_room+pool.hidden<19)return true;
                }
            }
            int upper=std::min(19,credit+int((q&miss).count())+
                               std::min<int>(2,(q&guaranteed_red).count()));
            if(upper<floor)return true;
            if(shore&&(complete||left<=3)){
                upper=std::min(upper,credit+pool.pack_upper(q,19-credit,fixed));
                if(upper<floor)return true;
            }
            if(shore)crossing+=upper;
        }
        // Every H row has at least thirteen disjoint partners. More precise
        // nineteen-shore crossing floors may be supplied by a separate proof.
        if(crossing<cross_floor)return true;
        if(!complete)return false;
        std::vector<std::pair<Set,int>> caps;
        auto add=[&](Set b,int c){
            b&=available;if(int(b.count())>c)caps.emplace_back(b,c);
        };
        add(guaranteed_red,2);
        for(int j=0;j<17;j++){
            Mask bit=1u<<j;
            add(pool.trace(bit,bit),upper_by_site[j]-occ[j]);
            if(occ[j]&&occ[j]+pool.hidden+int((available&pool.trace(bit,bit)).count())<7)return true;
            for(int i=0;i<j;i++){
                Mask pair=bit|(1u<<i);int old=0;
                for(Mask a:fixed)old+=(a&pair)==pair;
                add(pool.trace(pair,pair),6-old);
            }
        }
        for(Mask a:fixed){
            Mask cut=a&~(1u<<17);Set multi;int seen_multi=0;
            for(Mask q:fixed)seen_multi+=std::popcount(a&q)>=2;
            for(Mask t=cut;;t=(t-1)&cut){
                if(t!=a){
                    int old=0;for(Mask b:fixed)old+=a!=b&&(a&b)==t;
                    int c[]={19,8,3,1};add(pool.trace(cut,t),c[std::popcount(t)]-old);
                }
                if(std::popcount(t)>=2)multi|=pool.trace(cut,t);
                if(!t)break;
            }
            add(multi,13-seen_multi);
        }
        // For nineteen intersecting rows the eighteen- and nineteen-fold
        // common disjoint-neighbor caps are five and four, respectively.
        for(int drop=-1;drop<19;drop++){
            Mask u=0;for(int i=0;i<19;i++)if(i!=drop)u|=fixed[i+1];
            int old=0;for(Mask a:fixed)old+=!(a&u);
            add(pool.trace(u&~(1u<<17),0), (drop<0?4:5)-old);
        }
        for(auto& g:caps)if(g.second<0)return true;
        auto capped=[&](Set cells,int need){
            int accounted=0;
            for(int i=0;i<30&&accounted+int(cells.count())>=need;i++){
                int best=-1,gain=0;
                for(int j=0;j<int(caps.size());j++){
                    int val=int((cells&caps[j].first).count())-caps[j].second;
                    if(val>gain){best=j;gain=val;}
                }
                if(best<0)break;
                accounted+=caps[best].second;cells&=~caps[best].first;
            }
            return accounted+int(cells.count());
        };
        if(capped(available,demand)<demand)return true;
        for(Mask a:fixed){
            int credit=a!=pool.root&&!(a&(1u<<17))?pool.hidden:0;
            for(Mask b:fixed)credit+=!(a&b);
            if(credit<13&&capped(available&pool.trace(a&~(1u<<17),0),13-credit)<13-credit)return true;
        }
        return false;
    }
};
