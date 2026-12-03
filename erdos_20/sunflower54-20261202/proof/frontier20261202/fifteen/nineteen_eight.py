"""Use the uniform disjointness degree nineteen bound on every potential eight-link."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261120_push/next'
raw=p/'cells55_m15_d19.bin';src=p/'cells15_peakcap2.bin'
if not raw.exists():
 c=src.read_bytes();raw.write_bytes(b''.join(c[i:i+16] for i in range(0,len(c),16)if c[i]<=19))
s=(p/'ordered_eight.cpp').read_text().replace('h+(d==15)<=6','h+(d==15)<=4').replace('h<=6;h++','h<=4;h++').replace('dp[h][deficit]>=11952','dp[h][deficit]>=12216');exe=p/'nineteen_eight'
if sys.argv[1]=='build':
 file=exe.with_suffix('.cpp');file.write_text(s);subprocess.run(['g++','-std=c++20','-O3',str(file),'-o',str(exe)],check=True)
else:
 v=int(sys.argv[1]);subprocess.run([exe,str(v),'0',q/'tokens.txt',q/'all_links.txt',raw,p/f'ordered8_{v}.txt',p/f'nineteen8_{v}.txt'],check=True)
