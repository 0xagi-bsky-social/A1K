"""Condition both known centers on the physical order-55 row and neighbor data."""
import subprocess
import sys
from build import here,front,old,board,repl,compile,test

header=(front/'single16/secondary_board.py').read_text().split("    header = '''")[1].split("'''.replace")[0]
header=header.replace('MASK_FILE',str(here/'domain55.txt')).replace('secondaryCompatible','compatible16')
def marks():
    s=(here/'marks.cpp').read_text()
    s=repl(s,test,header)
    p=here/'physical_marks.cpp';p.write_text(s);compile(p,[])
    dest=here/'physical_roles.txt'
    subprocess.run([p.with_suffix(''),old/'all_links.txt',dest],check=True)
    table={}
    for line in dest.open():
        a,k,d,w,x,y=map(int,line.split());t=a,k,d;table[t]=max(table.get(t,0),w)
    with (here/'physical_exact.txt').open('w') as out:
        for k,w in sorted(table.items()):print(*k,w,file=out)
def solver():
    s=(here/'board17.cpp').read_text().replace(str(here/'roles.txt'),str(here/'physical_roles.txt')).replace(str(here/'exact.txt'),str(here/'physical_exact.txt'))
    s=repl(s,test,header)
    s=repl(s,'struct Search {',f'#include "{here.parent}/reciprocal18/anchor16.hpp"\nstruct Search {{\n    Anchor16 anchor16;')
    s=repl(s,'F.clear();A.clear();cross.clear();',f'anchor16.setup("{here}/anchor55.txt",f,1<<point);\n        F.clear();A.clear();cross.clear();')
    s=repl(s,'compatible++;','compatible++;if(!anchor16.anchor(H,u,mapping,q))continue;')
    s=repl(s,'&& reciprocal.complete(H,u,mapping)','&& reciprocal.complete(H,u,mapping) && anchor16.full(fixed,D)')
    p=here/'physical17.cpp';p.write_text(s)
    flags='BOARD_SIZE=17 EXACT_TAIL ROOT_ORBITS SELECT_LABELS THIRD_STAR UNIVERSAL_FLAGS PARTIAL_PRICES SECOND_ORBITS FAST_CAPACITY RELAX_LAST_DP DONOR_SELECTION FAST_COLORS FAST_SIGNATURES ROLE_PRICES NEW_EDGE_CEILINGS COMPACT_ORBITS MATE_CORE FAST_TAIL_COUNTS DYNAMIC_TAIL PARTNER12 GENERAL_RECIPROCAL RECIPROCAL_PRICES ROOT_EDGE_SCORES SECOND_EDGE_SCORES LOCAL_SHORE12 ALL_TWELVE_CLOSED TRACK_SHORE_PRICES SEGMENT_JOURNAL'.split()
    compile(p,flags)
    s=(here/'run.py').read_text()
    s=s.replace("here/'board17'","here/'physical17'").replace("here/'exact.txt'","here/'physical_exact.txt'").replace("here/'roles.txt'","here/'physical_roles.txt',here/'anchor55.txt',here/'domain55.txt'")
    runner=here/'physical_search.py';runner.write_text(s)
def check_marks():
    s=(old/'verify_marks_nov27.cpp').read_text()
    s=repl(s,'    while(getline(input,line)){','''    map<vector<int>,unsigned> domain;ifstream loc("domain55.txt");int ld;unsigned lm;
    while(loc>>ld>>lm){vector<int> v(ld);for(int& x:v)loc>>x;domain[v]=lm;}
    while(getline(input,line)){''')
    s=repl(s,'if(bit_width(unsigned(used))>=board)continue;','if(bit_width(unsigned(used))>=board||d<6||d>15)continue;')
    s=repl(s,'        for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){','''        vector<int> sorted;for(unsigned t:rows)sorted.push_back(t);sort(sorted.begin(),sorted.end());unsigned mask=domain.at(sorted);
        for(int x=0;x<n;x++)if(mask&(1u<<min(x,span)))for(int y=0;y<n;y++)if(x!=y){''')
    p=here/'verify_physical_marks.cpp';p.write_text(s);compile(p,['CHECK_BOARD=17'])
    subprocess.run([p.with_suffix(''),old/'all_links.txt',here/'physical_exact.txt',here/'physical_roles.txt'],cwd=here,check=True)
if __name__=='__main__':
    for mode in sys.argv[1:]:{'marks':marks,'solver':solver,'check':check_marks}[mode]()
