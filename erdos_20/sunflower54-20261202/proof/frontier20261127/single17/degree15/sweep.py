"""All co-occurring complete 17- and 15-point stars in 55-member four-families."""
from pathlib import Path
from collections import Counter
import subprocess,sys
H=Path(__file__).resolve().parent;S=H.parents[1]/'single18';sys.path.insert(0,str(S/'degree15'))
from model18 import model,R,shape,vertices,physical,only
from anchors import import_seventeen
from supports import shape as shapes
from domains import bit
def setup(idx):
    import_seventeen()
    roles=[s.split() for s in (R/'adjacent17/target_roles.txt').read_text().splitlines() if int(s.split()[1])==idx]
    domains={}
    for j,r in enumerate(roles):
        r[0]=str(j);q=int(r[3]);graph=shape([bit(e)^(1<<q) for e in shapes[r[2]] if q in e])
        domains[j]=[i for i,f in enumerate(physical(15)) if any(shape([e^(1<<v) for e in f if e>>v&1])==graph for v in vertices(f))]
    return roles,domains
def run(stage,idx):
    roles,domains=setup(idx);base=H/f'root_{idx}';base.mkdir(exist_ok=True);ids=sorted({i for D in domains.values() for i in D})
    if stage=='input':
        expected=''.join(' '.join(r)+'\n' for r in roles)
        if (base/'roles.txt').exists() and (base/'roles.txt').read_text()==expected and all((base/f'point_{i}/tasks.txt').is_file() and (base/f'point_{i}/tasks.txt').stat().st_size>0 for i in ids):
            print('complete input already present',idx,len(ids),flush=True);return
        (base/'roles.txt').write_text(''.join(' '.join(r)+'\n' for r in roles));(base/'target_degree.txt').write_text('17\n')
        for nm in {r[4] for r in roles}:
            f=base/f'orient_{nm}.txt'
            if not f.exists():f.symlink_to(R/f.name)
        print('root',idx,'roles',roles,'compatible pair counts',[len(domains[j]) for j in domains],flush=True)
        gen=model.module(model.anchors,15);gen.H=base;gen.ROLEFILE=base/'roles.txt';argv=sys.argv;sys.argv=['',*map(str,ids)];gen.main();sys.argv=argv
    elif stage=='run':
        for i in ids:
            d=base/f'point_{i}';tasks=(d/'tasks.txt').read_text().splitlines()
            ck=d/'checked.log'
            if ck.exists() and [v.split()[0] for v in ck.read_text().splitlines() if v] == [v.split()[0] for v in tasks]:
                if all((d/v.split()[0]/'strong_hard.txt').exists() for v in tasks):
                    print('already verified',idx,i,len(tasks),flush=True);continue
            with ck.open('w') as checks:
                for line in tasks:
                    x=line.split();w=d/x[0]
                    with (w/'results.log').open('w') as f:subprocess.run(['/tmp/sfp20q15_raw',*x,'17','15'],cwd=d,stdout=f,check=True)
                    with (w/'sieves.log').open('w') as f:
                        for v in [[],['strong']]:subprocess.run(['/tmp/sfp20q15_sieve',*x,*v],cwd=d,stdout=f,check=True)
                    subprocess.run(['/tmp/sfp20q15_replay',*x],cwd=d,stdout=checks,check=True)
            print('raw completed',idx,i,len(tasks),flush=True)
    elif stage=='charts':
        test=model.module(model.independent,15);test.H=base;test.MOBILE_ROLES=base/'roles.txt';test.MOBILE_DEGREE=17;test.inspect_case=only
        for i in ids:test.anchored(i)
    elif stage=='stats':
        for j,r in enumerate(roles):
            ct=Counter();missing=[]
            for i in domains[j]:
                d=base/f'point_{i}';tasks=(d/'tasks.txt').read_text().splitlines()
                for line in tasks:
                    x=line.split();t=x[0]
                    if int(t.split('_')[1])!=j:continue
                    w=d/t;p=w/'strong_hard.txt';r0=w/'results.log'
                    if not(p.exists() and r0.exists()):missing.append((i,t));continue
                    data=r0.read_text().splitlines()[-1].split();assert data[0]=='summary'
                    ct.update(roles=1,boards=int(data[5]),layouts=int(data[7]),remaining=len(p.read_text().splitlines()))
            print(idx,j,*r[2:],'compatible physical stars',len(domains[j]),dict(ct),'unprocessed',len(missing))
if __name__=='__main__':
    import fcntl
    stage=sys.argv[1];idx=int(sys.argv[2])
    if stage in ('run','input'):
        with (H/f'.root_{idx}.lock').open('a') as lock:
            fcntl.flock(lock,fcntl.LOCK_EX);run(stage,idx)
    else:run(stage,idx)
