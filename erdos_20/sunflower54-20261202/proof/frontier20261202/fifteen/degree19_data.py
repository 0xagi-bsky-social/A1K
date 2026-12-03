"""Serialize and screen the minimum-nine, maximum-fifteen physical incidence domains."""
from pathlib import Path
import sys,subprocess
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261120_push/next';s=(p/'spectra19.cpp').read_text()
s=s.replace('assert(argc==7)','assert(argc==8)').replace('if(d<8||d>15)','if(d<9||d>15)').replace('if(*min_element(D.begin(),D.end())<8)','if(*min_element(D.begin(),D.end())<9)').replace('left<=4','left<=3')
s=s.replace('vector<Row>rows(R.begin(),R.end());R.clear();','''vector<Row>rows(R.begin(),R.end());R.clear();
 ofstream archive(argv[7],ios::binary);array<int,3> meta{pad,int(stars.size()),int(rows.size())};archive.write(reinterpret_cast<const char*>(meta.data()),sizeof(meta));
 archive.write(reinterpret_cast<const char*>(stars.data()),stars.size()*sizeof(Star));archive.write(reinterpret_cast<const char*>(rows.data()),rows.size()*sizeof(Row));archive.close();''')
exe=p/'degree19_data'
if sys.argv[1]=='build':
 f=exe.with_suffix('.cpp');f.write_text(s);subprocess.run(['g++','-std=c++20','-O3',str(f),'-o',str(exe)],check=True)
else:
 v=int(sys.argv[1]);subprocess.run([exe,str(v),q/'tokens.txt',q/'all_links.txt',p/'cells55_m15_d19_c1.bin',p/f'nineteen8_{v}.txt',p/f'degree19_spectra{v}.txt',p/f'degree19_data{v}.bin'],check=True)
