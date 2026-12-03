"""Recover exact rational prices and propagate every compulsory near-equality in a finite case."""
import json,sys
from subprocess import run
from hull_price import P,system,table_data,exact,np,context
def integer_case(i,v=7,k=5,scope=20,force=False,solve=True):
    folder,H,ts,cs=context(i,v,k,scope,force);goal=57-scope-k
    tables=table_data(folder/f'{i}.tables')
    b,d,w,e,iteration=json.loads((folder/f'{i}.hull.json').read_text());coef=[a for j,a in w]+sum(e,[])
    scales=[q for q in range(1,1001) if all(abs(round(a*q/d)*d-a*q)<=q for a in coef)][:1]+[d]
    options=[]
    for den in scales:
        ww=[(j,round(a*den/d)) for j,a in w if round(a*den/d)>0]
        ee=[[round(a*den/d) for a in row] for row in e]
        z=exact(len(ts),cs,tables,den,ww,ee);options.append((z/den,den,z,ww,ee))
    _,den,cap,w,e=min(options,key=lambda o:o[0]);slack=cap-goal*den
    (folder/f'{i}.exact.json').write_text(json.dumps([den,cap,w,e])+'\n')
    if slack<0:print(i,'price',cap,den,'excluded',flush=True);return
    cert=[];n=len(ts);extra=[];coverage=[0]*n
    for j,g in w:
        ix,ub=cs[j]
        for k in ix:coverage[k]+=g
        lb=ub-slack//g
        if lb>0:extra.append(([k for k in range(n) if k not in ix],goal-lb))
    for (I,tab),eta in zip(tables,e):
        for j,g in zip(I,eta):coverage[j]+=g
        vals=tab@np.asarray(eta,dtype=np.int64);peak=max(0,int(max(vals,default=0)))
        kept=tab[vals>=peak-slack];cert.append((I,kept))
    for j,q in enumerate(coverage):
        if q>den:extra.append(([j],slack//(q-den)))
    rows=iter((folder/f'{i}.in').read_text().splitlines());n,g,c,nt=map(int,next(rows).split());limits=next(rows);oldcuts=[next(rows) for _ in range(c)]
    output=[' '.join(map(str,[n,g,c+len(extra),nt+len(cert)])),limits,*oldcuts]
    output.extend(' '.join(map(str,[len(I),ub,*I])) for I,ub in extra);output.extend(list(rows))
    for I,a in cert:
        output.append(' '.join(map(str,[len(I),len(a),*I])));output.extend(' '.join(map(str,row))for row in a)
    path=folder/f'{i}.restricted.in';path.write_text('\n'.join(output)+'\n')
    print(i,'cap',cap,'scale',den,'surviving table rows',[len(a) for I,a in cert],flush=True)
    if not solve:return
    result=run([sys.argv[1],str(path.relative_to(P))],cwd=P,text=True,capture_output=True,check=True)
    (folder/f'{i}.decision').write_text(result.stdout);print(result.stdout.strip(),flush=True)
if __name__=='__main__':
 for i in map(int,sys.argv[2:]):integer_case(i)
