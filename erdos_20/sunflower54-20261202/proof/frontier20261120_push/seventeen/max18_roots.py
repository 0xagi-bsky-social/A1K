"""Cross a necessary minimum-price physical root with the full point-degree inventory."""
from full_corner import compile_libs, reconstruct, find_price, check_price, realize, banned
from marked_orbits import maps, move, E
from physical_peak13 import signature
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from collections import Counter
import json, sys

P=Path(__file__).resolve().parent
S=P.parent/'stars'

def root_list():
    allowed={tuple(map(tuple,r)) for r in json.loads((P/'partner18_pointed.json').read_text())}
    out=[]
    for i,line in enumerate((S/'overlap_13.partial.jsonl').open()):
        h,e,ds,cols=json.loads(line)
        if min(ds)<8 or signature(h,e,ds) not in allowed:continue
        assert 60+2*sum(h)+sum(e)-sum(ds)<=18
        for j,col in enumerate(cols):
            if len(col)>13:continue
            orbit=[tuple(sorted(move(t,m) for t in col)) for m in maps(tuple(h),tuple(e),tuple(ds))]
            if tuple(col)==min(orbit):out.append([i,j,h,e,ds,col])
    assert i+1==len(json.loads((P/'template_manifest_13.json').read_text()))
    return out

def pointed(lift):
    y=lift['dual'];A,B,C=y[-3:]
    tokens=[tuple(map(int,l.split())) for l in (S/'tokens_17.txt').open()]
    price=dict(zip(tokens,y))
    with TemporaryDirectory() as tmp:
        tmp=Path(tmp);src=tmp/'prices';exe=tmp/'pr'
        src.write_text(str(A)+'\n'+''.join(' '.join(map(str,(*k,v)))+'\n' for k,v in price.items()))
        run(['c++','-std=c++20','-O3',P/'pointed_links.cpp','-o',exe],check=True)
        lines=run([exe,S,'16',src],capture_output=True,text=True,check=True).stdout.splitlines()
    opts={}
    for line in lines:
        lo,*k=map(int,line.split());opts[tuple(k)]=lo
    return price,opts

def prepare(excess=None,subset=None):
    lift=json.loads((S/'join_lifted_no20_17_18_12.json').read_text())
    A,B,C=lift['dual'][-3:]
    prices,opts=pointed(lift)
    inputs=root_list()
    inventories=json.loads((P.parent/'extern/edge17/max18_inventory.json').read_text())
    work=[]
    for k,(i,j,h,e,d,col) in enumerate(inputs):
        if subset is not None and k not in subset:continue
        z=-(60+2*sum(h)+sum(e)-sum(d))*B-sum(h)*C
        z-=sum(prices[t] for t in signature(h,e,d))
        base=57*z;possible=True
        for pt,degree in enumerate(d):
            rest=[q for q in range(4) if q!=pt]
            ix=[E.index(tuple(sorted((pt,q)))) for q in rest]
            sig=tuple(4*h[q]+e[k] for q,k in zip(rest,ix))
            fields=ix+[6+k for k in ix]+[12+q for q in rest]
            shape=[sum(((w>>bit)&1)<<a for a,bit in enumerate(fields)) for w in col]
            key=(degree,*sig,*sorted(t for t in shape if t))
            if key not in opts:possible=False;break
            base+=opts[key]
        keep=[]
        if excess is not None:
            ok,correction=excess[k]
            possible=possible and ok
            base+=correction
        if possible:
            for idx,(ceil,ns) in enumerate(inventories):
                tail=[n-d.count(q) for q,n in enumerate(ns,6)]
                if min(tail)<0 or any(n and (q,) not in opts for q,n in enumerate(tail,6)):continue
                floor=max(lift['floor'],(19836*100000-ceil+1199999)//1200000)
                if base+sum(n*opts[q,] for q,n in enumerate(tail,6) if n)<=A-2*floor*B-72*C:keep.append(idx)
        work.append([i,j,h,e,d,col,keep])
    print('P13 concrete orbits',len(inputs),'inventories',len(inventories),'nonempty roots',sum(bool(r[-1]) for r in work),flush=True)
    return work

def main(mode):
    path=P/'max18_physical.json'
    if mode in ('prepare','cover'):
        work=prepare()
        if mode=='cover':assert work==json.loads(path.read_text())
        else:path.write_text(json.dumps(work,separators=(',',':'))+'\n')
        return
    work=json.loads(path.read_text());ext=P.parent/'extern/edge17'
    inventories=json.loads((ext/'max18_inventory.json').read_text())
    left=list(map(lambda x:x[1],json.loads((ext/'max18_open.json').read_text())))
    need={i for i,(_,ns) in enumerate(inventories) if ns in left}
    print('pending-inventory snapshot',len(need),'compatible roots',sum(bool(need.intersection(r[-1])) for r in work),
          'profile-root pairs',sum(len(need.intersection(r[-1])) for r in work),flush=True)
    dest=P/('max18_matrix_all.jsonl' if mode in ('all','allcheck') else 'max18_matrix.jsonl')
    check=mode in ('check','allcheck')
    known={k:v for k,v in map(json.loads,dest.open())} if dest.exists() else {}
    with TemporaryDirectory() as tmp:
        libs=compile_libs(Path(tmp));ct=Counter()
        for k,(i,j,h,e,d,col,ids) in enumerate(work):
            if mode=='solve' and not need.intersection(ids):continue
            if check and k not in known:continue
            f=realize(h,e,col)
            if k in known and not check:continue
            if banned(f):leaf=['dense']
            else:
                mat,b,u=reconstruct(libs[0],d,f,board=17,dis_limit=18)
                c=known[k][1] if check and known[k][0]=='price' else None if check else find_price(mat,b,u)
                if c:assert check_price(mat,b,u,c)
                leaf=['price',c] if c else ['open']
            if check:assert leaf==known[k]
            else:
                with dest.open('a') as out:out.write(json.dumps([k,leaf],separators=(',',':'))+'\n')
            ct[leaf[0]]+=1
            if sum(ct.values())%40==0:print('through',k,dict(ct),flush=True)
    print('completed',dict(ct),flush=True)
if __name__=='__main__':main(sys.argv[1])
