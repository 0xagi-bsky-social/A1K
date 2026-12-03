"""Rebuild larger two-center word domains without the earlier point-mark restrictions."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).resolve().parent;six=p.parent/'sixteen';base=p.parents[1]/'frontier20261120_push/next';exe=p/'coarse_word16'
if sys.argv[1]=='build':
 s=(p/'word_marks16.cpp').read_text().replace('if(compatible16(rows,u))','').replace('ThirdStars::key(a,b,c)','ThirdStars::partial(a,b,c,c)');f=exe.with_suffix('.cpp');f.write_text(s);subprocess.run(['g++','-std=c++20','-O3','-I'+str(base),str(f),'-o',str(exe)],check=True)
else:subprocess.run([exe,base/'all_links.txt',p/'coarse_word16.txt',p/'word16_dictionary.txt'],check=True)
