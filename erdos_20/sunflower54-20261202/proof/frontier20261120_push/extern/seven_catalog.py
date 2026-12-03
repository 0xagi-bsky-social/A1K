from seven_mixed import P,system
from pathlib import Path
import json,sys,subprocess,tempfile
folder=P/'cps_seven_mixed';i=1;H=json.loads((P/'cps_18_7_7/cases.json').read_text())[i];ts,cs=system(7,H)
models=[P.parent/('density' if d<10 else 'stars')/((f'all_low_{d}' if d<10 else f'eligible_{d}')+'.txt') for d in range(6,17)]
s=' '.join(map(str,[7,len(H),len(ts),*H,*ts]))+'\n'
with tempfile.TemporaryDirectory() as tmp:
 p=Path(tmp);exe=p/'surface';subprocess.run(['g++','-O3','-std=c++20',str(P/'full_surface.cpp'),'-o',str(exe)],check=True)
 result=subprocess.run([str(exe),*map(str,models)],input=s,text=True,capture_output=True,check=True)
 print(result.stderr,end='',flush=True)
 text=(folder/'1.in').read_text().splitlines(True);n,g,c,k=map(int,text[0].split())
 mixed=' '.join(map(str,[n,g,c,k+7]))+'\n'+''.join(text[1:])+result.stdout
 (folder/'1_full.in').write_text(mixed)
 exe=p/'domain';subprocess.run(['g++','-O2','-std=c++20',str(P/'domains.cpp'),'-o',str(exe)],check=True)
 from er_price import replay
 final=json.loads((folder/'final_price.json').read_text())
 caps=[([i for i,t in enumerate(ts) if t>>p&1],10) for p in range(7)]
 cs.extend(caps);w=[(j,1) for j,z in final[1]]
 assert replay(len(ts),cs,3,w)==96
 assert all((j,1) in w for j in range(len(cs)-7,len(cs)))
 # Every charged site constraint must attain equality at total 32.
 raw=iter(mixed.splitlines());line=next(raw);n,g,c,nt=map(int,line.split());lines=[line,next(raw)]
 lines.extend(next(raw) for _ in range(c))
 for j in range(nt):
    line=next(raw);a,k,*I=map(int,line.split());rows=[next(raw) for _ in range(k)]
    if j>=nt-7:
       assert max(sum(map(int,r.split())) for r in rows)==10
       rows=[r for r in rows if sum(map(int,r.split()))==10]
       assert len(rows)==3;line=' '.join(map(str,[a,len(rows),*I]))
    lines.extend([line,*rows])
 (folder/'1_equality.in').write_text('\n'.join(lines)+'\n')
 result=subprocess.run([str(exe),'cps_seven_mixed/1_equality.in'],cwd=P,text=True,capture_output=True,check=True)
 print(result.stdout,end='',flush=True);assert result.stdout.strip().endswith(' 1 0')
