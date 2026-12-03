"""Exact seventeen-site enumerator with the unique sixteen and the order-55 local incidence bound."""
from pathlib import Path
import subprocess,sys
here=Path(__file__).resolve().parent;front=here.parents[1];old=front.parent/'frontier20261120_push/next';board=front/'board17_general'
def repl(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b)
def compile(p,flags):
    subprocess.run(['g++','-O3','-std=c++20','-march=native','-I'+str(old),*['-D'+v for v in flags],str(p),'-o',str(p.with_suffix(''))],check=True)
test='''
bool compatible16(const vector<int>& rows,int centre){
    int d=rows.size();array<int,17> occ{};
    for(int t:rows)for(int z=t;z;z&=z-1)occ[countr_zero(unsigned(z))]++;
    for(int t:rows){int w=-3;for(int z=t;z;z&=z-1)w+=occ[countr_zero(unsigned(z))];
        if(w>2*d-8+bool(t&(1<<centre)))return false;}
    return true;
}
'''
def marks():
    s=(front/'regular17/emit_roles17.cpp').read_text();s=repl(s,'using Triple=array<int,3>;',test+'\nusing Triple=array<int,3>;')
    s=repl(s,'if(span>=V)continue;','if(span>=V||d<6||d>15)continue;')
    s=repl(s,'for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(u!=v){','for(int u=0;u<n;u++)if(compatible16(rows,u))for(int v=0;v<n;v++)if(u!=v){')
    p=here/'marks.cpp';p.write_text(s);compile(p,[])
    out=here/'roles.txt';subprocess.run([str(p.with_suffix('')),str(old/'all_links.txt'),str(out)],check=True)
    T={}
    for l in out.open():
        a,b,d,w,x,y=map(int,l.split());key=a,b,d;T[key]=max(T.get(key,0),w)
    with (here/'exact.txt').open('w') as f:
        for k,w in sorted(T.items()):print(*k,w,file=f)
def solver():
    s=(old/'pair14.cpp').read_text()
    s=repl(s,'int requiredWeight(int n,int mate){',test+'\nint requiredWeight(int n,int mate){')
    s=repl(s,'if(n==55)edges=min(edges,546);','if(n==55)edges=min(edges,544);')
    s=repl(s,'D=root.d;ecap=D>=19?17:D;','assert(N==55&&V==17&&root.d==16);D=16;ecap=15;')
    s=repl(s,'lowerDegree=max(1,4*N-D-(V-2)*ecap);firstWeight=weight(root.f);','lowerDegree=6;firstWeight=weight(root.f);')
    s=repl(s,'void match(const Template& H,int u){','void match(const Template& H,int u){if(!compatible16(H.f,u))return;')
    s=repl(s,'ifstream table("all_two_marks"+to_string(V)+".txt");',f'ifstream table("{here}/exact.txt");')
    s=repl(s,'ifstream roles("roles_two_marks"+to_string(V)+".txt");',f'ifstream roles("{here}/roles.txt");')
    flags='BOARD_SIZE=17 EXACT_TAIL ROOT_ORBITS SELECT_LABELS THIRD_STAR UNIVERSAL_FLAGS PARTIAL_PRICES SECOND_ORBITS FAST_CAPACITY RELAX_LAST_DP DONOR_SELECTION FAST_COLORS FAST_SIGNATURES ROLE_PRICES NEW_EDGE_CEILINGS COMPACT_ORBITS MATE_CORE FAST_TAIL_COUNTS DYNAMIC_TAIL PARTNER12 GENERAL_RECIPROCAL RECIPROCAL_PRICES ROOT_EDGE_SCORES SECOND_EDGE_SCORES LOCAL_SHORE12 ALL_TWELVE_CLOSED TRACK_SHORE_PRICES SEGMENT_JOURNAL'.split()
    p=here/'board17.cpp';p.write_text(s);compile(p,flags)
if __name__=='__main__':
    for a in sys.argv[1:]:{'marks':marks,'solver':solver}[a]()
