"""Price complete star donors against the physical disjoint-count ceiling of each sixteen-row."""
import subprocess
from build import here,front,old,board,compile,repl
from physical import header

def build():
    donor=(old/'donor_selection.hpp').read_text()
    donor=repl(donor,'int k=graphKind(t.f,u),b2=contribution(t,u),vertices=0;','if(!compatible16(t.f,u))continue;\n                int k=graphKind(t.f,u),b2=contribution(t,u),vertices=0;')
    donor=repl(donor,'int centered=6*(N+1-mate)*D-W;','int centered=6*(N+1-mate)*D-W;for(int row:root.f)centered+=cell55Bonus(root.f,row);')
    (here/'donor55.hpp').write_text(donor)
    edges=(board/'edge_scores.hpp').read_text()
    edges=repl(edges,'pvalue[i]=3*f.size();','pvalue[i]=3*f.size()-cell55Bonus(f,r);')
    (here/'row_scores55.hpp').write_text(edges)
    s=(here/'physical17.cpp').read_text()
    func='''int cell55Bonus(const vector<int>& rows,int chosen){
    static const auto mx=[](){
        array<int,512> cap{};cap.fill(-1);
        ifstream in("ANCHOR");assert(in);int a,b,c;
        while(in>>a>>b>>c){array<int,8> v{};for(int &x:v)in>>x;auto &g=cap[64*a+8*b+c];g=max(g,v[0]);}
        return cap;
    }();
    int k=0;for(int bits=chosen;bits;bits&=bits-1){int x=bits&-bits,t=0;
        for(int f:rows)if(f!=chosen)t+=((f&chosen)==x)+4*((f&chosen)==(x^chosen));k=8*k+t;}
    // A missing trace signature is already excluded elsewhere. Zero bonus is conservative.
    return mx[k]<0?0:6*(20-mx[k]);
}
'''.replace('ANCHOR',str(here/'anchor55.txt'))
    s=repl(s,'#include "donor_selection.hpp"',func+'\n#include "donor55.hpp"')
    s=repl(s,'#include "../../frontier20261127/board17_general/edge_scores.hpp"','#include "row_scores55.hpp"')
    p=here/'donor17.cpp';p.write_text(s)
    flags='BOARD_SIZE=17 EXACT_TAIL ROOT_ORBITS SELECT_LABELS THIRD_STAR UNIVERSAL_FLAGS PARTIAL_PRICES SECOND_ORBITS FAST_CAPACITY RELAX_LAST_DP DONOR_SELECTION FAST_COLORS FAST_SIGNATURES ROLE_PRICES NEW_EDGE_CEILINGS COMPACT_ORBITS MATE_CORE FAST_TAIL_COUNTS DYNAMIC_TAIL PARTNER12 GENERAL_RECIPROCAL RECIPROCAL_PRICES ROOT_EDGE_SCORES SECOND_EDGE_SCORES LOCAL_SHORE12 ALL_TWELVE_CLOSED TRACK_SHORE_PRICES SEGMENT_JOURNAL'.split()
    compile(p,flags)
    s=(here/'run.py').read_text().replace("here/'board17'","here/'donor17'").replace("here/'exact.txt'","here/'physical_exact.txt'").replace("here/'roles.txt'","here/'physical_roles.txt',here/'anchor55.txt',here/'domain55.txt'")
    (here/'donor_search.py').write_text(s)
if __name__=='__main__':build()
