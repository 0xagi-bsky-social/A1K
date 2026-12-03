"""Use the six-point exterior forced by the twelve-site lower bound on a twenty-shore."""
from subprocess import run
from hull_price import context,solve_lp,P,np
from private6_hull import loadgroups
from price_triple_classes import classes
from price_joint_classes import local
import json,sys

def system(i):
    f,H,ts,cs=context(i,6,3);f.mkdir(exist_ok=True)
    for h in H:cs.append(([j for j,t in enumerate(ts)if (t&h).bit_count()>=2],13-sum((a&h).bit_count()>=2 for a in H)))
    cs.append(([j for j,t in enumerate(ts)if t.bit_count()==3],17))
    small=local(6,H,ts,cs,34)
    if small is None:return f,H,ts,cs,None,None
    path=f/f'{i}.fullgroups'
    if not path.exists():
        models=[P.parent/('density' if d<10 else 'stars')/((f'all_low_{d}' if d<10 else f'eligible_{d}')+'.txt')for d in range(6,17)]
        for d in (15,16):models[d-6]=P/f'pointpoly_7_4/degree_links/allowed_{d}.txt'
        src=' '.join(map(str,[6,3,len(ts),*H,*ts]))+'\n'
        z=run(['/tmp/shore_group_surface',*map(str,models)],input=src,text=True,capture_output=True,check=True)
        path.write_text(z.stdout);print(i,'spot models',z.stderr.splitlines(),flush=True)
    return f,H,ts,cs,small+loadgroups(path),classes(ts,cs)

def go(i):
    f,H,ts,cs,tab,tri=system(i)
    if tab is None:print(i,'local none',flush=True);return
    for high in range(-2,6):
        fixed=cs[:]
        if high>=-1:
            for p in range(6):
                if p!=high:fixed.append(([j for j,t in enumerate(ts) if t>>p&1],15-sum(t>>p&1 for t in H)))
        tabs=tab+[tri];b,d,w,e,it=solve_lp(len(ts),fixed,tabs,34,downsets=(len(tabs)-1,))
        (f/f'{i}.high{high}.json').write_text(json.dumps([b,d,w,e])+'\n')
        print(i,'exception location',high,'price',b/d,'iterations',it,flush=True)
        if high==-2 and b<34*d:break
if __name__=='__main__':
    for i in map(int,sys.argv[1:]):go(i)
