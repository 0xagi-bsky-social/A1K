"""Check whole reciprocal port words at all neighbors of an isolated maximum."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).resolve().parent;s=(p/'eight_ports.cpp').read_text()
def edit(a,b):
    global s
    assert a in s,a;s=s.replace(a,b)
edit('if(*min_element(D.begin(),D.end())!=8)continue;','if(*min_element(D.begin(),D.end())<8||count(D.begin(),D.end(),15)!=1)continue;')
edit('if(D[x]!=8)','if(D[x]!=15)')
edit('if(d==8)eights.push_back(K);if(d<11||d>15','if(d==15)eights.push_back(K);if(d<8||d>14')
edit('array<T,8> loc,slot;','array<T,15> loc,slot;')
edit('i<8;i++','i<15;i++');edit('int lo=8,hi=8;','int lo=15,hi=15;');edit('go(go,255)','go(go,32767)')
src=p/'nonadjacent_port15.cpp';exe=src.with_suffix('')
if sys.argv[1]=='build':
    src.write_text(s);subprocess.run(['g++','-O3','-std=c++20',str(src),'-o',str(exe)],check=True)
else:
    v=sys.argv[1];q=p.parents[1]/'frontier20261120_push/next'
    subprocess.run([exe,v,'0',q/'tokens.txt',q/'all_links.txt',p/'cells15_peakcap3.bin',p/f'ordinary_peak{v}.txt',p/f'ordinary_ports{v}.txt'],check=True)
