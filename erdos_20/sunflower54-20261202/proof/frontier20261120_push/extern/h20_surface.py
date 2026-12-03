"""Add complete exterior point-link projections to a pre-existing shore instance."""
from pathlib import Path
import json,sys
from subprocess import run
from narrow_price import P,system
from clp_price import find
from er_price import replay
s,v,k,index=map(int,sys.argv[1:5])
folder=P/f'cps_{s}_{v}_{k}';H=json.loads((folder/'cases.json').read_text())[index]
ts,cs=system(v,H,k,k<=5);models=[P.parent/('density' if d<10 else 'stars')/((f'all_low_{d}' if d<10 else f'eligible_{d}')+'.txt') for d in range(6,17)]
result=run([sys.argv[5],*map(str,models)],input=' '.join(map(str,[v,k,len(ts),*H,*ts]))+'\n',text=True,capture_output=True,check=True)
print(result.stderr,flush=True);raw=iter(result.stdout.splitlines());caps=[]
for p in range(v):
 a,b,*I=map(int,next(raw).split());cap=max((sum(map(int,next(raw).split())) for _ in range(b)),default=0);caps.append((I,cap))
cs.extend(caps);d,w=find(len(ts),cs);upper=replay(len(ts),cs,d,w)
print('caps',caps,'residual LP',upper/d,flush=True)
path=folder/f'{index}_surface.in';lines=(folder/f'{index}.in').read_text().splitlines(True);n,g,c,nt=map(int,lines[0].split())
path.write_text(' '.join(map(str,[n,g,c,nt+v]))+'\n'+''.join(lines[1:])+result.stdout)
if upper<g*d:print('LP closure',flush=True)
else:print(run([sys.argv[6],str(path.relative_to(P))],cwd=P,text=True,capture_output=True,check=True).stdout,flush=True)
