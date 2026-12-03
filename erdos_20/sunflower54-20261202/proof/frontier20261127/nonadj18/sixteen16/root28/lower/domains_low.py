"""Exact marked physical link domains at ordered degrees 16/15, 16/14 and 15/15."""
from pathlib import Path
from collections import Counter
from itertools import combinations
import sys,types
H=Path(__file__).resolve().parent
TOP=H.parent;MAIN=TOP.parent;BASE=MAIN.parent
sys.path.insert(0,str(TOP));sys.path.insert(0,str(MAIN))
from extract import selected
from graph_check import shape as signature
from domains import physical,components,vertices,autos,bit
from split_domains import all_labels
import anchors,independent
from supports import shape
pairs={ (16,15):[(a,b) for a in (0,1,2) for b in (0,4,10)],(16,14):[(a,1) for a in (0,1)],(15,15):[(0,0),(0,1),(0,4),(0,10),(1,4),(4,4),(4,10),(10,10)]}
def graph(ff,u):return signature([e^(1<<u) for e in ff if e>>u&1])
def module(source,ds):
    old=Path(source.__file__).read_text()
    old=old.replace('physical(16)','physical(SOURCE)').replace('==16','==SOURCE')
    m=types.ModuleType('current_'+source.__name__);m.__dict__['SOURCE']=ds
    exec(compile(old,str(source.__file__),'exec'),m.__dict__);return m
def install(ds,dt):
    base=H/f'd{ds}_{dt}';base.mkdir(exist_ok=True)
    ids={b for a,b in pairs[ds,dt]};roles=[]
    for b in sorted(ids):
        (_,core),(long,tail)=components(physical(dt)[b])
        assert len(core) in (9,10) and len(long)<=9
        name=f'shape{dt}type{b}';far=str(len(core));shape[name]={tuple(vertices((e,))) for e in tail}
        assert all_labels(core,6)==list(map(int,(BASE/f'orient_{far}.txt').read_text().split()))
        path=base/f'orient_{far}.txt'
        if not path.exists():path.symlink_to(BASE/path.name)
        for v in sorted({min(pi[x] for pi in autos(tail)) for x in vertices(tail)}):
            g=graph(tail,v)
            if not selected(g):continue
            roles.append((len(roles),b,name,v,far,sum(v in e for e in shape[name])))
    return base,roles
def run(stage,ds,dt):
    base,roles=install(ds,dt);gen=module(anchors,ds)
    (base/'target_degree.txt').write_text(f'{dt}\n');(base/'source_degree.txt').write_text(f'{ds}\n')
    for a in sorted({a for a,b in pairs[ds,dt]}):
        rolefile=base/f'roles_{a}.txt';target={b for aa,b in pairs[ds,dt] if aa==a}
        if stage=='input':
            rolefile.write_text(''.join(' '.join(map(str,r))+'\n' for r in roles if r[1] in target))
            gen.H=base;gen.ROLEFILE=rolefile;gen.REUSE=BASE/'sixteen17' if ds==16 else None
            argv=sys.argv;sys.argv=['',str(a)];gen.main();sys.argv=argv
        if stage=='charts':
            test=module(independent,ds);test.H=base;test.MOBILE_ROLES=rolefile;test.MOBILE_DEGREE=dt
            from check_charts import only
            test.inspect_case=only;test.anchored(a)
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
