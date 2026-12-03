"""Specialise the fixed-board two-complete-star enumerator to the exact 55/17/17 case."""
from pathlib import Path
import subprocess,sys
here=Path(__file__).resolve().parent
inv=here.parent
front=inv.parents[1]
old=front.parent/'frontier20261120_push/next'
board=front/'board17_general'
def replace(s,x,y):
    assert s.count(x)==1,x
    return s.replace(x,y)
physical=r"""
bool countClique(const vector<int>& adj,unsigned m,int k){
    if(!k)return true;
    while(popcount(m)>=k){unsigned bit=m&-m;m^=bit;
        if(countClique(adj,m&adj[countr_zero(bit)],k-1))return true;}
    return false;
}
bool compatible17(const vector<int>& family,int center){
    int d=family.size();vector<int> adj(d);
    for(int i=0;i<d;i++){int weight=0;
        for(int j=0;j<d;j++)if(i!=j){int t=popcount((unsigned)(family[i]&family[j]));weight+=t;if(t)adj[i]|=1<<j;}
        if(weight>2*d-11+3*int(bool(family[i]>>center&1)))return false;
    }
    bool touched=false;for(int t:family)touched|=bool(t>>center&1);
    return !countClique(adj,(1u<<d)-1,touched?9:8);
}
"""
def build_emitter():
    s=(front/'regular17/emit_roles17.cpp').read_text().replace('using Triple=array<int,3>;',physical+'\nusing Triple=array<int,3>;')
    s=replace(s,'if(span>=V)continue;', 'if(span>=V||d<8||d>14)continue;')
    s=replace(s,'for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(u!=v){','for(int u=0;u<n;u++)if(compatible17(rows,u))for(int v=0;v<n;v++)if(u!=v){')
    src=here/'emit_two_marked.cpp';src.write_text(s)
    subprocess.run(['g++','-std=c++20','-O3','-I'+str(old),str(src),'-o',str(here/'emit_two_marked')],check=True)
def emit():
    for second in ['', '_second']:
        out=here/f'role{second}.txt'
        subprocess.run([str(here/'emit_two_marked'),str(inv/f'physical{second}.txt'),str(out)],check=True)
        table={}
        for l in out.open():
            a,b,c,w,dp,dq=map(int,l.split());table[a,b,c]=max(w,table.get((a,b,c),0))
        with (here/f'exact{second}.txt').open('w') as target:
            for key,w in sorted(table.items()):print(*key,w,file=target)
def build():
    s=(old/'pair14.cpp').read_text();s=replace(s,'int requiredWeight(int n,int mate){',physical+'\nint requiredWeight(int n,int mate){')
    s=replace(s,'if(n==55)edges=min(edges,546);','if(n==55)edges=min(edges,544);')
    s=replace(s,'D=root.d;ecap=D>=19?17:D;','assert(N==55&&V==17&&root.d==17);D=root.d;ecap=14;')
    s=replace(s,'lowerDegree=max(1,4*N-D-(V-2)*ecap);firstWeight=weight(root.f);','lowerDegree=8;firstWeight=weight(root.f);')
    s=replace(s,'void match(const Template& H,int u){','void match(const Template& H,int u){ if(!compatible17(H.f,u))return;')
    s=replace(s,'ifstream table("all_two_marks"+to_string(V)+".txt");',f'ifstream table("{here}/exact.txt");')
    s=replace(s,'ifstream roles("roles_two_marks"+to_string(V)+".txt");',f'ifstream roles("{here}/role.txt");')
    cpp=here/'root17board.cpp';cpp.write_text(s)
    flags='BOARD_SIZE=17 EXACT_TAIL ROOT_ORBITS SELECT_LABELS THIRD_STAR UNIVERSAL_FLAGS PARTIAL_PRICES SECOND_ORBITS FAST_CAPACITY RELAX_LAST_DP DONOR_SELECTION FAST_COLORS FAST_SIGNATURES ROLE_PRICES NEW_EDGE_CEILINGS COMPACT_ORBITS MATE_CORE FAST_TAIL_COUNTS DYNAMIC_TAIL PARTNER12 GENERAL_RECIPROCAL RECIPROCAL_PRICES ROOT_EDGE_SCORES SECOND_EDGE_SCORES LOCAL_SHORE12 ALL_TWELVE_CLOSED TRACK_SHORE_PRICES SEGMENT_JOURNAL'.split()
    subprocess.run(['g++','-O3','-std=c++20','-march=native','-I'+str(old),*['-D'+f for f in flags],str(cpp),'-o',str(here/'root17board')],check=True)
if __name__=='__main__':
    for mode in sys.argv[1:]:{'build':build,'emitter':build_emitter,'emit':emit}[mode]()
