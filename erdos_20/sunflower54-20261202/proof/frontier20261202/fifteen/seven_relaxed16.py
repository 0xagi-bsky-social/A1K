"""Independent superset test dropping the upstream full-seven-link price filter."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).resolve().parent;six=p.parent/'sixteen';base=p.parents[1]/'frontier20261120_push/next'
out=p/'seven_relaxed16';cells=p.parents[1]/'frontier20261127/triple_moments/cells_55_16_18.bin'
if sys.argv[1]=='build':
 s=(p/'seven_hist16.cpp').read_text();a=s.index('if(d!=7)return false;for(int t:origins');b=s.index('});pool.erase',a);s=s[:a]+'return false;'+s[b:]
 s=s.replace('if(!allowed.at(sorted))continue;','').replace('if(allowed.at(sorted)>>x&1){int g=shape','{int g=shape')
 s=s.replace('int nodes=0;auto solve=', 'int nodes=0,reason=0;auto solve=');a=s.index('int nodes=0,reason=0;');b=s.index('return 1;',a);piece=s[a:b];n=piece.count('return 0;');ls=piece.split('return 0;');piece=ls[0]+''.join('{reason='+str(i)+';return 0;}'+tail for i,tail in enumerate(ls[1:],1));s=s[:a]+piece+s[b:]
 s=s.replace('<<answer<<" "<<nodes<<"\\n"','<<answer<<" "<<nodes<<" "<<reason<<"\\n"').replace('<<nodes<<endl;place++;','<<nodes<<" last obstruction "<<reason<<endl;place++;');f=out.with_suffix('.cpp');f.write_text(s);subprocess.run(['g++','-std=c++20','-O3','-march=native',str(f),'-o',str(out)],check=True)
else:
 ids=list(map(int,sys.argv[1:]));batch=p/'seven_relaxed16_wanted.txt';batch.write_text(''.join(f'{i} 1\n'for i in ids));subprocess.run([out,'18','19',base/'tokens.txt',base/'all_links.txt',cells,batch,p/'seven_relaxed16_cases.txt'],check=True)
