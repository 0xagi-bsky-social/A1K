"""Exact incident row degree domains for a degree-fifteen point having no maximum-degree neighbor."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).resolve().parent;s=(p/'eight_initial.cpp').read_text()
def edit(a,b):
    global s
    assert a in s,a;s=s.replace(a,b)
edit('if(*min_element(d.begin(),d.end())<8)continue;', 'if(*min_element(d.begin(),d.end())<8||count(d.begin(),d.end(),15)!=1)continue;')
print(s[s.index('if(!ok)continue;'):s.index('int uncon=test(false);')][:3300]) if sys.argv[1]=='inspect' else None
edit('if(d[x]!=8)','if(d[x]!=15)');edit('if(d!=8)continue;','if(d!=15)continue;')
edit('int lo=8,hi=8;','int lo=15,hi=15;')
edit('return go(go,{},255);','return go(go,{},32767);');edit('int avoid=test(true);','int avoid=uncon;')
src=p/'ordinary_peak.cpp';exe=src.with_suffix('')
if sys.argv[1]=='build':
    src.write_text(s);subprocess.run(['g++','-O3','-std=c++20',str(src),'-o',str(exe)],check=True)
elif sys.argv[1]!='inspect':
    v=sys.argv[1];q=p.parents[1]/'frontier20261120_push/next'
    subprocess.run([exe,p/'cells15_peakcap3.bin',q/'all_links.txt',p/f'ordinary_peak{v}.txt',v],check=True)
