"""Row-corner separation on the seventeen-site board with graph degree at most eighteen."""
from collections import Counter
from functools import lru_cache
from ctypes import POINTER
from itertools import combinations_with_replacement
import json,sys
from hull_price import P,np
from clp_price import create,destroy,load,log,solve,dual,optimal,I,D
from twin_ports import check
O=P/'edge17';O.mkdir(exist_ok=True)

@lru_cache(maxsize=None)
def data(maxg):
    F=P.parent/'stars';tok=np.loadtxt(F/'tokens_17.txt',dtype=np.int32);rb=np.fromfile(F/'rows_17.bin',dtype='<u2').reshape(-1,4)
    v=tok[rb];h=(v[:,:,1:]//4).sum(axis=(1,2))//3;e=(v[:,:,1:]%4).sum(axis=(1,2))//2;g=60+2*h+e-v[:,:,0].sum(axis=1)
    keep=(g<=maxg)&(g>=13)&(1+h+e<=13)&((v[:,:,0]==16).sum(axis=1)<=1)
    rows=rb[keep];g=g[keep];h=h[keep];deg=tok[rows,0];ex=(tok[:,1:]//4+tok[:,1:]%4).sum(axis=1)
    stars=[];dupes=set()
    for l in (F/'stars_17.txt').read_text().splitlines():
        d,W,s,*t=map(int,l.split());T=tuple(t)
        if (d==16 and not s) or (d>=15 and min(ex[t])>d-9):continue
        if (d,T) in dupes:continue
        dupes.add((d,T));stars.append((d,W,T))
    return tok,stars,rows,g,h,deg

def domain(maxg,inventory):
    t,stars,rows,g,hs,degs=data(maxg)
    if inventory:
        keep=np.all(np.stack([(degs==d).sum(axis=1)<=v for d,v in enumerate(inventory,6)]),axis=0);rows=rows[keep];g=g[keep];hs=hs[keep];stars=[(d,W,T)for d,W,T in stars if inventory[d-6]]
    while len(rows):
        ext=set(map(int,np.unique(rows)));stars=[s for s in stars if all(j in ext for j in s[2])]
        avail=np.zeros(len(t),dtype=bool)
        for d,W,T in stars:avail[list(T)]=1
        keep=np.all(avail[rows],axis=1)
        if all(keep):break
        rows=rows[keep];g=g[keep];hs=hs[keep]
    return len(t),stars,rows,g,hs

def gen(maxg,threshold,inventory=None):
    nt,st,rr,gg,hh=domain(maxg,inventory)
    good={int(j):k for k,j in enumerate(np.unique(rr))};nr=len(good);dc=sorted({s[0] for s in st})
    if not dc or not len(rr):return None
    ids={d:nr+(dc.index(d) if inventory else 0) for d in dc};pts=nr+(len(dc) if inventory else 1);eq=pts+1
    lb,trip,sixteen=eq,eq+1,eq+2;N=eq+3
    ix=[];val=[];ptr=[0];hi=[]
    def add(v,m):
        for j,b in v:
            if b:ix.append(j);val.append(b)
        ptr.append(len(ix));hi.append(m)
    for d,W,T in st:
        item=[(good[j],c)for j,c in Counter(T).items()]+[(ids[d],1),(sixteen,int(d==16))]
        add(item,inventory[d-6]if inventory else(1 if d==16 else 17))
    for R,g,t in zip(rr,gg,hh):
        add([(good[int(j)],-c)for j,c in Counter(R).items()]+[(pts,1),(lb,-int(g)),(trip,-int(t))],57)
    tail=[(ids[d],-inventory[d-6])for d in dc] if inventory else[(nr,-17)]
    add(tail+[(pts,-57),(lb,2*threshold),(trip,72),(sixteen,-1)],1)
    return eq,N,np.array(ptr,dtype=np.int32),np.array(ix,dtype=np.int32),np.array(val,dtype=np.int32),hi,len(st),len(rr)

def attempt(maxg,threshold,n=None,name='global'):
    out=O/f'ports_{maxg}_{threshold}_{name}.json'
    v=gen(maxg,threshold,n)
    if v is None:
        print(name,'empty',flush=True);out.write_text(json.dumps([n,'empty'])+'\n');return
    eq,N,p,ix,val,hi,ns,nr=v;print(name,'domain',ns,nr,flush=True)
    obj=np.zeros(len(hi));obj[-1]=-1
    ar=(p,ix,val.astype(float),np.zeros(len(hi)),np.asarray(hi,dtype=float),obj,np.r_[np.zeros(eq),np.full(N-eq,-1e50)],np.zeros(N));m=create()
    try:
        log(m,0);load(m,len(hi),N,*[a.ctypes.data_as(POINTER(I if j<2 else D))for j,a in enumerate(ar)]);solve(m,0);assert optimal(m);dy=dual(m);d=10**8
        y=[round(-dy[j]*d)if j<eq else max(0,round(-dy[j]*d)) for j in range(N)]
    finally:destroy(m)
    b=check(N,p,ix,val,hi,y,d);out.write_text(json.dumps([n,threshold,ns,nr,d,b,y],separators=(',',':'))+'\n');print(name,'strict',b,d,flush=True)
if __name__=='__main__':
    mg,thr=map(int,sys.argv[1:3]);attempt(mg,thr)
