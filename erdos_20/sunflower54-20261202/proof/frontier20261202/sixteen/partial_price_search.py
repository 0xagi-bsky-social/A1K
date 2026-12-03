"""Binding another coordinate can only decrease the upper degree of a donor-only row."""
import sys
from pathlib import Path
from coverage import here
from descend import replace_once,compile_cpp


def inputs():
    s=(here/'secondary_prices.hpp').read_text()
    s=replace_once(s,'unsigned char upper[17][17][17]{};','unsigned char upper[17][17][17]{},one[3][17]{},two[3][17][17]{};')
    s=replace_once(s,'if(z)m.live[a][b]|=1u<<c;', '''if(z){
                    m.live[a][b]|=1u<<c;int coords[3]{a,b,c};
                    for(int h=0;h<3;h++){
                        auto& one=m.one[h][coords[h]];one=std::max<int>(one,z);
                        auto& two=m.two[h][coords[(h+1)%3]][coords[(h+2)%3]];two=std::max<int>(two,z);
                    }
                }''')
    at=s.index('    int limit(int r,')
    s=s[:at]+'''    struct Step{int i,before,after;};
    using Steps=std::vector<std::vector<Step>>;
    Steps steps(const std::vector<int>& labels,const std::vector<int>& order)const{
        Steps by(order.size());unsigned visited=0;for(int x:labels)visited|=1u<<x;
        for(int k=0;k<int(order.size());k++){
            int z=order[k];for(int i=0;i<int(constraints.size());i++){
                const auto& t=constraints[i];int adj[3]{t.a,t.b,t.c},old=0,now=0;
                for(int j=0;j<3;j++){if(visited>>adj[j]&1)old|=1<<j;if(adj[j]==z)now|=1<<j;}
                if(now)by[k].push_back({i,old,old|now});
            }visited|=1u<<z;
        }
        return by;
    }
    int upper(const Constraint& t,int type,const std::array<int,V>& mapping)const{
        int start=21-early[t.row];if(!type)return start;
        const auto& a=*t.graph;int label[3]{t.a,t.b,t.c};
        auto pos=[&](int j){return std::countr_zero(unsigned(mapping[label[j]]));};
        int n=0;if(type==7)n=a.upper[pos(0)][pos(1)][pos(2)];
        else if(std::popcount(unsigned(type))==1){int k=std::countr_zero(unsigned(type));n=a.one[k][pos(k)];}
        else{int k=std::countr_zero(unsigned(7^type));n=a.two[k][pos((k+1)%3)][pos((k+2)%3)];}
        return std::min(start,n);
    }
    int update(const std::vector<Step>& step,const std::array<int,V>& mapping)const{
        int delta=0;for(const auto& s:step){
            const auto& t=constraints[s.i];int a=upper(t,s.before,mapping),b=upper(t,s.after,mapping);
            if(!b)return -1;assert(a>=b);delta+=a-b;
        }return delta;
    }
'''+s[at:]
    (here/'partial_caps.hpp').write_text(s)
    for low in (11,12):
        s=(here/f'priced{low}.cpp').read_text()
        for old,new in [
          ('#include "secondary_prices.hpp"','#include "partial_caps.hpp"\n#include "anchor_isomorphisms.hpp"'),
          ('struct Search { RootFrames','struct Search { AnchorIsomorphisms iso;RootFrames'),
          ('        do{\n            for(int j=0;j<int(labels.size());j++)mapping[labels[j]]=1<<images[j];',
           '''        const auto bindSteps=secondary.steps(labels,order);
        const auto& matches=iso.get(nearGraph,cross,labels,images);
        for(const auto& images:matches){
            for(int j=0;j<int(labels.size());j++)mapping[labels[j]]=1<<images[j];'''),
          ('            sort(graph.begin(),graph.end());if(graph!=cross)continue;','            sort(graph.begin(),graph.end());assert(graph==cross);'),
          ('        }while(next_permutation(images.begin(),images.end()));','        }'),
          ('        F.clear();A.clear();cross.clear();','        iso.cache.clear();F.clear();A.clear();cross.clear();'),
          ('''                    int delta=20-min<int>(localMate.cap[t],qlimit)-secondary.early[r];assert(delta>=0);
                    int extra=max(0,forcedLoss+delta-12)-max(0,forcedLoss-12);
                    forcedLoss+=delta;
                    for(int j=0;j<PartialMarkPrices::count;j++){
                        bound[j]-=6*(PartialMarkPrices::a[j]*extra+PartialMarkPrices::c[j]*delta);
                        if(bound[j]<priceFloor[j]){pruned++;fixed.resize(base);return;}
                    }''','''                    assert(qlimit<=localMate.cap[t]);'''),
          ('int y=countr_zero(unsigned(bit));Cost child=bound;', '''int y=countr_zero(unsigned(bit));Cost child=bound;
                        int delta=secondary.update(bindSteps[depth],mapping);if(delta<0)continue;
                        int extra=max(0,forcedLoss+delta-12)-max(0,forcedLoss-12);
                        bool costOK=true;for(int j=0;j<PartialMarkPrices::count;j++){
                            child[j]-=6*(PartialMarkPrices::a[j]*extra+PartialMarkPrices::c[j]*delta);
                            if(child[j]<priceFloor[j])costOK=false;
                        }
                        if(!costOK)continue;''')]:
            s=replace_once(s,old,new)
        assert s.count('live,child,forcedLoss)')==2
        s=s.replace('live,child,forcedLoss)','live,child,forcedLoss+delta)')
        s=replace_once(s,'return count>=12?std::min(MATE_CAP,18):MATE_CAP;','return count>=12?std::min(MATE_CAP,18):count==11?std::min(MATE_CAP,19):MATE_CAP;')
        p=here/f'partial{low}.cpp';p.write_text(s);compile_cpp(p,(here/f'order55_{low}.flags').read_text().split())


if __name__=='__main__':inputs()
