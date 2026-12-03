"""Update a continuing positive-pair search with the nineteen-neighbor theorem."""
from pathlib import Path
import os,subprocess,sys,shutil,hashlib,json
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261127';v=int(sys.argv[1])
h=(p/'low_peak_domains.hpp').read_text().replace('for(auto& r:dp)if(r[loss]>=11952)return true;return false;','for(int h=0;h<=(cap==1?1:2);h++)if(dp[h][loss]>=12216)return true;return false;')
assert '>=12216' in h
(p/'pair19_domains.hpp').write_text(h)
code=(p/f'low_high_pairs{v}.cpp').read_text().replace('low_peak_domains.hpp','pair19_domains.hpp').replace(str(q/'triple_moments/cells_55_15_18.bin'),str(p/'cells55_m15_d19.bin'))
exe=p/f'pair19_{v}';src=exe.with_suffix('.cpp');src.write_text(code)
flags=(p/f'degreecover55_{v}.flags').read_text().split();flags=[f for f in flags if f not in ('DONOR_SELECTION','SEGMENT_JOURNAL')]
subprocess.run(['g++','-std=c++20','-O3','-DMATE_CAP=19','-march=native',*['-I'+str(j)for j in(q/'board18_general',q/'single16',q/'single16/reciprocal18',q.parent/'frontier20261120_push/next')],*['-D'+f for f in flags],str(src),'-o',str(exe)],check=True)
if len(sys.argv)>2:
 live=p/f'low_high_pairs{v}';backup=p/f'low_high_pairs{v}_d20'
 if not backup.exists():shutil.copy2(live,backup)
 previous={f.name:f.stat().st_size for f in p.glob(f'allpair_{v}_*out')}
 (p/f'pair19_change{v}.json').write_text(json.dumps(dict(previous=previous,previous_sha256=hashlib.sha256(live.read_bytes()).hexdigest(),sha256=hashlib.sha256(exe.read_bytes()).hexdigest()),sort_keys=True)+'\n')
 temp=p/f'new_pair19_{v}';shutil.copy2(exe,temp);os.replace(temp,live)
