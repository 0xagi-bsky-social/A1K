"""Search for a high-degree partner of a 19-root on seventeen sites."""
from collections import Counter
from ctypes import POINTER
import json,sys
from seventeen_ports import O,data,domain,np
from clp_price import create,destroy,load,log,optimal,solve,dual,D,I
from twin_ports import check

def extremal(k):
    best=0;states=[]
    for h in range(1,21):
        for l in range(19,58-h):
            b=57-h-l
            if l==19 and h>4:continue
            if 2*max(0,k+1-(20-h))>l and b>20-h:continue
            used=19*h+2*max(0,l-20); eb2=min((20-h)*b,2*(b*b//4))
            if used+max(0,(k+1)*b-eb2)>k*l:continue
            mass=19*h+k*l+min(18*b,eb2+k*l-used)
            states.append([h,l,mass//2]);best=max(best,mass//2)
    return best,states

def pool(k):
    bounds=json.loads((O/'bounds.json').read_text());_,st,_,_,_=domain(19,None);raw={d:max(w for i,w,t in st if i==d)for d in sorted({i for i,w,t in st})};hi,states=extremal(k);cases=[]
    for b,n in bounds:
        if n[0]:continue
        w=min(b//100000,sum(z*raw.get(d,0)for d,z in enumerate(n,6)));floor=(19836-w+11)//12
        if floor<=hi:cases.append([n,max(floor,467)])
    return cases,hi,states

def model(n,k,lo,hi,states):
    _,st,rr,gs,hs=domain(19,n);ns={d:m for d,m in enumerate(n,6)if m};ids={int(j):i for i,j in enumerate(np.unique(rr))};DID={d:len(ids)+i for i,d in enumerate(ns)};rows=len(ids)+len(ns);eq=rows+1;N=eq+8;pre=[0];ix=[];val=[];ub=[]
    def add(v,maxv):
        for j,c in v:
            if c:ix.append(j);val.append(c)
        pre.append(len(ix));ub.append(maxv)
    options=[(h,l) for h,l,e in states if e>=lo and h>=max(1,4*n[1])]
    if not len(options):return None
    minh=min(h for h,l in options);maxh=max(h for h,l in options);minl=min(l for h,l in options)
    if not len(rr) or any(z and d not in {s[0]for s in st}for d,z in ns.items()):return None
    for d,w,t in st:add([(ids[j],c)for j,c in Counter(t).items()]+[(DID[d],1)],ns[d])
    for row,g,t in zip(rr,gs,hs):
        g=int(g);v=[(ids[int(j)],-c)for j,c in Counter(row).items()]+[(rows,1),(eq,-g),(eq+1,g),(eq+2,-int(t)),(eq+3,-int(g==19)),(eq+4,int(g==19)),(eq+5,-int(g<=k)),(eq+6,19*int(g==19)-g*int(g<=k)),(eq+7,-int(g==19 and any(data(19)[0][j][0]==7 for j in row)))];add(v,57)
    add([(DID[d],-z)for d,z in ns.items()]+[(rows,-57),(eq,2*lo),(eq+1,-2*hi),(eq+2,72),(eq+3,minh),(eq+4,-maxh),(eq+5,minl),(eq+7,4*n[1])],1)
    return eq,N,np.array(pre,dtype=np.int32),np.array(ix,dtype=np.int32),np.array(val,dtype=np.int32),ub,len(st),len(rr)

def run(k,limit,selected=None):
    cases,hi,states=pool(k);print('neighbor cap',k,'graph max edges',hi,'moment profiles',len(cases),flush=True);result=[]
    for i,(n,lo) in enumerate(cases[:limit]):
        if selected is not None and i not in selected:continue
        f=O/f'partner{k}_{i}.json'
        if not f.exists():
            v=model(n,k,lo,hi,states)
            if v is None:f.write_text(json.dumps([n,lo,'none'])+'\n')
            else:
                eq,N,p,j,vs,ub,ns,nr=v;obj=np.zeros(len(ub));obj[-1]=-1
                par=[p,j,vs.astype(float),np.zeros(len(ub)),np.array(ub,dtype=float),obj,np.r_[np.zeros(eq),np.full(N-eq,-1e50)],np.zeros(N)];M=create()
                try:
                    log(M,0);load(M,len(ub),N,*[a.ctypes.data_as(POINTER(I if x<2 else D))for x,a in enumerate(par)]);solve(M,0);assert optimal(M);y=dual(M);d=10**8;w=[round(-y[z]*d)if z<eq else max(0,round(-y[z]*d))for z in range(N)]
                finally:destroy(M)
                b=check(N,p,j,vs,ub,w,d);f.write_text(json.dumps([n,lo,ns,nr,d,b,w],separators=(',',':'))+'\n')
        x=json.loads(f.read_text());closed=len(x)==3 or x[5]<x[4];result.append(closed);print(i,n,lo,'impossible',closed,flush=True)
    print('total',len(result),'closed',sum(result),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
