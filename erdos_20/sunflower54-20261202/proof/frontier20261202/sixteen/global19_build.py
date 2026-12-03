from coverage import here,ord17
from descend import compile_cpp,replace_once

def build():
    shared=(ord17/'shared_gate.hpp').read_text()
    shared=replace_once(shared,'totalLoss+=20-it->second.largestDisjoint;', 'totalLoss+=19-std::min(19,it->second.largestDisjoint);')
    shared=replace_once(shared,'>=11952-W','>=12216-W');(here/'global19_shared.hpp').write_text(shared)
    h=(here/'certified_partial_caps.hpp').read_text()
    h=h.replace('best<21','best<20').replace('21-best','20-best').replace('21-early','20-early')
    (here/'global19_caps.hpp').write_text(h)
    origin=ord17/'anchor_pair19.txt';out=here/'anchor_under20.txt'
    with out.open('w') as f:
        for l in origin.open():
            cells=list(map(int,l.split()));assert len(cells)==11 and sum(cells[3:])==39
            if cells[3]<=19:f.write(l)
    for low in (11,12):
        s=(here/f'certified{low}.cpp').read_text()
        for old,new in [('min(edges,544)','min(edges,522)'),('#define MATE_CAP 20','#define MATE_CAP 19'),
                        ('#include "'+str(ord17/'shared_gate.hpp')+'"','#include "global19_shared.hpp"'),
                        ('#include "certified_partial_caps.hpp"','#include "global19_caps.hpp"'),
                        ('secondary.earlyTotal-12','secondary.earlyTotal-1'),('forcedLoss+delta-12','forcedLoss+delta-1'),
                        ('secondary.rowLimit[word]=ceiling;', 'ceiling=std::min(19,ceiling);secondary.rowLimit[word]=ceiling;'),
                        (str(origin),str(out))]:
            s=replace_once(s,old,new)
        assert s.count('forcedLoss-12')==2;s=s.replace('forcedLoss-12','forcedLoss-1')
        p=here/f'global19_{low}.cpp';p.write_text(s);compile_cpp(p,(here/f'order55_{low}.flags').read_text().split())
if __name__=='__main__':build()
