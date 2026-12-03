"""Independently compute literal three-mark, edge and nondominated-payoff tables for order 56."""
from driver import here,board,raw,front,base,repl,compile
import sys,subprocess
def source(name):
    script=front/'board17_general'/name
    body=script.read_text().split('with TemporaryDirectory() as tmp:')[0];state={'__file__':str(script)}
    exec(compile_python(body,str(script),'exec'),state);return state['code']
from builtins import compile as compile_python
load='''    map<vector<int>,unsigned> domain;ifstream loc("domain_masks.txt");int ld;unsigned lm;while(loc>>ld>>lm){vector<int> v(ld);for(int&x:v)loc>>x;domain[v]=lm;}'''
def reciprocal(marked):
    s=source('replay_extended.py').replace('[16]','[17]').replace('<16;','<17;').replace('used>>16','used>>17').replace('if(d<1||d>18)','if(d<1||d>15)').replace('int cap=14;cap<=18','int cap=15;cap<=15').replace('extended_tables/reciprocal_',('marked_' if marked else '')+'reciprocal_')
    if marked:
        s=repl(s,'    while(getline(rows,line)){',load+'\n    while(getline(rows,line)){')
        s=repl(s,'        int W=3*d*d;', '''        unsigned permitted=0;if(d>=8){
                    auto sorted=triples;sort(sorted.begin(),sorted.end());int n=bit_width(unsigned(used));int mask=domain.at(sorted);
                    for(int p=0;p<17;p++)if(mask&(1u<<min(n,p)))permitted|=1u<<p;}
                int W=3*d*d;''')
        s=repl(s,'int x=v[0],y=v[1],z=v[2];','int x=v[0],y=v[1],z=v[2];if(!(permitted&(1u<<x)))continue;')
        s=repl(s,'int offset=ids[p][q][t]','if(!(permitted&(1u<<p)))continue;int offset=ids[p][q][t]')
    f=here/('check_mark_recip.cpp' if marked else 'check_recip.cpp');f.write_text(s);compile(f)
    pref=('marked_' if marked else '')+'reciprocal_15';subprocess.run([str(f.with_suffix('')),str(raw/'all_links.txt'),pref+'.txt',pref+'_graphs.txt'],cwd=here,check=True)
def edges():
    s=source('replay_edge_scores.py').replace('if(d<=18)for','if(d<=15)for')
    f=here/'check_edge.cpp';f.write_text(s);compile(f,['CHECK_BOARD=18']);subprocess.run([str(f.with_suffix('')),str(raw/'all_links.txt'),str(board/'all_two_marks18.txt')],cwd=here,check=True)
def roles():
    s=(raw/'verify_marks_nov27.cpp').read_text();s=repl(s,'    while(getline(input,line)){',load+'\n    while(getline(input,line)){')
    s=repl(s,'if(bit_width(unsigned(used))>=board)continue;','if(bit_width(unsigned(used))>=board||d<8||d>15)continue;')
    s=repl(s,'        for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){','''        vector<int> sorted;for(unsigned t:rows)sorted.push_back(t);sort(sorted.begin(),sorted.end());auto mask=domain.at(sorted);
        for(int x=0;x<n;x++)if(mask&(1u<<min(x,span)))for(int y=0;y<n;y++)if(x!=y){''')
    f=here/'check_roles.cpp';f.write_text(s);compile(f,['CHECK_BOARD=18']);subprocess.run([str(f.with_suffix('')),str(raw/'all_links.txt'),str(here/'exact.txt'),str(here/'roles.txt')],cwd=here,check=True)
if __name__=='__main__':
    for arg in sys.argv[1:]:{'reciprocal':lambda:reciprocal(False),'marked':lambda:reciprocal(True),'edges':edges,'roles':roles}[arg]()
