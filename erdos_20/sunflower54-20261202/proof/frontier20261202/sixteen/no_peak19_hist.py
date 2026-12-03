"""Attempt the case in which none of the sixteen peak members has nineteen disjoint mates."""
from marked_partners import p,base,cells
import subprocess,sys

def build():
 # The physical program reads only rows containing p, so cap18 applies to every row admitted there.
 s=(p/'no19_hist_roots.cpp').read_text().replace('12540*A+3648*B:12540*(A+B)-8892*B','12312*A+3648*B:12312*(A+B)-8658*B').replace('no19_tasks_','no_peak_tasks_').replace('no19_physical_','no_peak_physical_')
 (p/'no_peak19_hist.cpp').write_text(s);subprocess.run(['g++','-std=c++20','-O3','-march=native',p/'no_peak19_hist.cpp','-o',p/'no_peak19_hist'],check=True)
def run(ids,cap=None):
 for i in ids:
  rows=list((p/f'no_peak19_marked_{i}.out').open());hs=[tuple(map(int,l.split()[:10]))for l in rows];assert all(not h[0] for h in hs)
  if cap:hs=hs[:cap]
  (p/f'no_peak_tasks_{i}.txt').write_text(''.join('0 '+' '.join(map(str,h))+'\n'for h in hs))
 b=p/'no_peak19_batch.txt';b.write_text(''.join(f'{i} 1\n'for i in ids));subprocess.run([p/'no_peak19_hist','18','19',base/'tokens.txt',base/'all_links.txt',cells,b,p/'no_peak19_terminal.txt'],check=True)
if __name__=='__main__':
 if sys.argv[1]=='build':build()
 else:run(list(map(int,sys.argv[1:])))
