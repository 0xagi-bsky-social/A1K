"""Tagged degree feasibility on all degree-nine physical links after the nineteen-neighbor exclusion."""
from pathlib import Path
import sys,subprocess
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261120_push/next'
s=(p/'eight_initial.cpp').read_text().replace('*min_element(d.begin(),d.end())<8','*min_element(d.begin(),d.end())<9').replace('d[x]!=8','d[x]!=9').replace('d!=8','d!=9').replace('int lo=8,hi=8;','int lo=9,hi=9;').replace('grades[j]:8','grades[j]:9').replace('go(go,{},255)','go(go,{},511)').replace('int avoid=test(true);','int avoid=uncon;')
raw=p/'cells55_m15_d19_c1.bin'
if not raw.exists():
 c=(p/'cells15_peakcap1.bin').read_bytes();raw.write_bytes(b''.join(c[i:i+16]for i in range(0,len(c),16)if c[i]<=19))
exe=p/'nine_initial19'
if sys.argv[1]=='build':
 f=exe.with_suffix('.cpp');f.write_text(s);subprocess.run(['g++','-std=c++20','-O3',str(f),'-o',str(exe)],check=True)
else:
 v=int(sys.argv[1]);subprocess.run([exe,raw,q/'all_links.txt',p/f'nine_init19_{v}.txt',str(v)],check=True)
