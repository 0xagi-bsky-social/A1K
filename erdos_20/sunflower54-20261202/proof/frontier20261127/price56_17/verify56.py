"""Reconstruct supplies and opposite-edge faces and replay the 56-row rational ceilings exactly."""
from pathlib import Path
import json,subprocess,sys
p=Path(__file__).resolve().parent;raw=p.parents[1]/'frontier20261120_push/next'
names={};attrs=[];allstars=[]
for ln in (p/'row_flags.txt').open():
    v=[int(z) for z in ln.split()];d,i,w,n=v[:4];tt=[]
    for j in range(4,len(v),20):
        key=(d,v[j+1],tuple(sorted({tuple(v[k:k+3]) for k in range(j+2,j+20,3)})))
        t=names.setdefault(key,len(names));tt.append(t)
        if t==len(attrs):attrs.append(key)
    assert len(tt)==d and sum(attrs[t][1] for t in tt)==w
    allstars.append((d,w,tuple(sorted(tt))))
for mate in map(int,sys.argv[1:]):
    profiles=json.loads((raw/f'inventories_56_14_{18 if mate==18 else 20}.json').read_text())
    for file in sorted([*(p/f'mate{mate}').glob('*.json'),*(p/f'mate{mate}_cover').glob('*.json')]):
        if file.with_suffix('.verified').exists():continue
        c=json.loads(file.read_text());i=int(file.stem[3:]);ns=c['counts'];assert profiles[i][1]==ns
        if c.get('open'):continue
        U={g:max(w for d,w,ts in allstars if d==g) for g,n in enumerate(ns) if n};L=19152-12*min(556,28*mate);slack=sum(ns[d]*x for d,x in U.items())-L
        weighted={s for s in allstars if s[0] in U and U[s[0]]-s[1]<=slack}
        def best(G):
            z={}
            for d,w,ts in G:
                for t in ts:z[t]=max(z.get(t,0),w)
            return z
        tops=best(weighted);row_floor=342-6*mate
        ext=L-(19152-330*mate-342)
        s=[f'{slack} {len(tops)} {row_floor} {ext}',' '.join(map(str,ns)),' '.join(str(U.get(d,0)) for d in range(15))]
        for t,value in tops.items():
            d,b,opts=attrs[t];s.append(' '.join(map(str,[t,d,b,value,len(opts),*(x for k in opts for x in k)])))
        out=subprocess.check_output(['/tmp/sun56_17_opposite_rows_n27'],input='\n'.join(s)+'\n',text=True)
        faces={tuple(map(int,r.split())) for r in out.splitlines()}
        if c.get('deletion_cover'):faces={r for r in faces if sum(attrs[t][0]==14 for t in r)<ns[14]}
        while True:
            symbols={t for r in faces for t in r}
            F={h for h in weighted if set(h[2])<=symbols}
            ts=best(F)
            R={r for r in faces if all(t in ts for t in r) and max(0,sum(attrs[t][1] for t in r)-ext)+sum(U[attrs[t][0]]-ts[t] for t in r)<=slack}
            if F==weighted and R==faces:break
            weighted,faces=F,R
        assert c['groups']==len(weighted) and c['rows']==len(faces)
        empty=set(U)-{d for d,w,tt in weighted}
        if empty:
            assert set(c['empty_degrees'])==empty
            line='empty compulsory degree '+str(sorted(empty))
        else:
            pi={int(t):x for t,x in c['price'].items()};assert set(pi)=={t for d,w,tt in weighted for t in tt}
            sc=c['scale'];z={g:max(w*sc+sum(pi[t] for t in tt) for d,w,tt in weighted if d==g) for g in U}
            low=min(sum(pi[t] for t in r) for r in faces);total=sum(ns[g]*v for g,v in z.items())-56*low
            assert total==c['upper'] and c['row_floor']==low and total<sc*L
            line=f'{len(weighted)} physical signatures {len(faces)} opposite-edge rows total {total} scale {sc} floor {L} strict shortfall {sc*L-total}'
        file.with_suffix('.verified').write_text(line+'\n');print(i,line,flush=True)
