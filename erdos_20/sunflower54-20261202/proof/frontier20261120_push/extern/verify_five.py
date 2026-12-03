"""Recheck the unrestricted K20,5 finite step from previous prices, point links and domains."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from itertools import chain
import json,sys,io
from hull_price import context,table_data,exact,P,np
from narrow_price import system,replay
from pair_counts import search
v=7;k=5;goal=32;folder=P/'cps_20_7_5'
base=[H for n,t,H,(d,w,b) in map(json.loads,(P/'narrow20_prices.jsonl').read_text().splitlines()) if (n,t)==(7,5) and b>=32*d]
records=json.loads((P/'fullcaps_20_7_5.json').read_text());assert [H for H,ds,c in records]==base and len(records)==61
models=[P.parent/('density' if d<10 else 'stars')/((f'all_low_{d}' if d<10 else f'eligible_{d}')+'.txt') for d in range(6,17)]
with TemporaryDirectory() as cache:
    tmp=Path(cache);solver=tmp/'domains';run(['g++','-O2','-std=c++20',str(P/'fast_domains.cpp'),'-o',str(solver)],check=True)
    capper=tmp/'caps';run(['g++','-O2','-std=c++20',str(P/'surface_caps.cpp'),'-o',str(capper)],check=True)
    src='';sets=[]
    for H,ds,_ in records:
        ts,cs=system(7,H,5,True);src+=' '.join(map(str,[v,k,len(ts),*H,*ts]))+'\n';sets.append((ts,cs))
    if '--full' in sys.argv:
        raw=run([str(capper),str(P.parent/'stars')],input=src,text=True,capture_output=True,check=True).stdout
        assert [list(map(int,l.split())) for l in raw.splitlines()]==[ds for H,ds,c in records]
    anchored=tmp/'anchored';run(['g++','-O2','-std=c++20',str(P/'anchored_surface.cpp'),'-o',str(anchored)],check=True)
    large=[];terminal=[]
    for i,((H,ds,(d,w,b)),(ts,cs)) in enumerate(zip(records,sets)):
        for j,ub in enumerate(ds):cs.append(([a for a,t in enumerate(ts) if t>>j&1],ub-sum(t>>j&1 for t in H)))
        assert replay(len(ts),cs,d,w)==b
        if b<32*d:continue
        large.append(i);file=folder/f'{i}.tables'
        if '--full' in sys.argv:
            src=' '.join(map(str,[v,k,len(ts),*H,*ts]))+'\n'
            assert run([str(anchored),*map(str,models)],input=src,text=True,capture_output=True,check=True).stdout==file.read_text()
        tables=table_data(file);den,cap,w,eta=json.loads((folder/f'{i}.exact.json').read_text())
        assert cap==exact(len(ts),cs,tables,den,w,eta) and all(g>=0 for j,g in w)
        if cap<goal*den:
            print(i,'strict covering',cap,den,flush=True);continue
        slack=cap-goal*den;extra=[];cov=[0]*len(ts);kept=[]
        for j,g in w:
            J,c=cs[j];assert g>0
            for a in J:cov[a]+=g
            lb=c-slack//g
            if lb>0:extra.append(([a for a in range(len(ts)) if a not in J],goal-lb))
        for (J,tab),payment in zip(tables,eta):
            for j,g in zip(J,payment):cov[j]+=g
            vals=tab@np.asarray(payment,dtype=np.int64);peak=max(0,max(vals,default=0));kept.append((J,tab[vals>=peak-slack]))
        for a,paid in enumerate(cov):
            if paid>den:extra.append(([a],slack//(paid-den)))
        out=io.StringIO();ans=search(v,H,ts,cs,goal,with_fibers=True,export=out)
        assert ans is None and out.getvalue()==(folder/f'{i}.in').read_text()
        raw=iter(out.getvalue().splitlines());n,g,c,nt=map(int,next(raw).split())
        lines=[' '.join(map(str,[n,g,c+len(extra),nt+len(kept)])),next(raw),*[next(raw) for _ in range(c)]]
        lines.extend(' '.join(map(str,[len(J),b,*J])) for J,b in extra);lines.extend(raw)
        for J,T in kept:
            lines.append(' '.join(map(str,[len(J),len(T),*J])));lines.extend(' '.join(map(str,r)) for r in T)
        fn=folder/f'{i}.restricted.in';assert fn.read_text()=='\n'.join(lines)+'\n'
        file=folder/f'{i}.decision' if (folder/f'{i}.decision').exists() else folder/f'{i}.fast'
        result=file.read_text().split();assert result[0]==str(fn.relative_to(P)) and result[2:]==['0']
        if '--run' in sys.argv or '--full' in sys.argv:
            rn=run([str(solver),str(fn.relative_to(P))],cwd=P,text=True,capture_output=True,check=True);assert rn.stdout.split()==result
        terminal.append((i,int(result[1])))
        print(i,'integer nodes',result[1],flush=True)
    assert len(large)==14 and len(terminal)==6
    print('all orbits',len(base),'point caps close',len(base)-len(large),'convex prices close',len(large)-len(terminal),'integer exclusions',terminal,'total nodes',sum(n for i,n in terminal),flush=True)
