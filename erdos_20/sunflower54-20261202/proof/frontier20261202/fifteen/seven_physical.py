"""Replay an externally supplied literal cover with the unweighted two-star search."""
from pathlib import Path
import subprocess,os,sys
here=Path(__file__).resolve().parent
q=here.parents[1]/'frontier20261127'
v=int(sys.argv[1]);assert v in (17,18)
inputfile=here/'seven_pair_roles.txt'
src=here/f'seven_high_star_pairs{v}.cpp';exe=src.with_suffix('')
spec=(here/f'six_high_pairs{v}.cpp').read_text()
old=str(here/'six_pair_roles.txt')
assert spec.count(old)==1;src.write_text(spec.replace(old,str(inputfile)))
flags=(here/f'degreecover55_{v}.flags').read_text().split()
flags=[f for f in flags if f not in ('DONOR_SELECTION','SEGMENT_JOURNAL')]
subprocess.run(['g++','-std=c++20','-O3','-march=native',*['-I'+str(z)for z in (q/'board18_general',q/'single16',q/'single16/reciprocal18',q.parent/'frontier20261120_push/next')],*['-D'+f for f in flags],str(src),'-o',str(exe)],check=True)
roots=sorted({int(l.split()[0])for l in inputfile.read_text().splitlines()})
for i in roots:
    print('begin',i,flush=True)
    subprocess.run([exe,'55','15',str(i),'-1'],cwd=q/f'board{v}_general',env=dict(os.environ,SUN18_MINIMUM_LOWER='6',SUN18_MINIMUM_UPPER='12'),check=True)
