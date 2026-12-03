"""Independently replay transferred and direct 17-site prices against the raw row catalogue."""
from functools import lru_cache
from collections import Counter
from pathlib import Path
import json,struct,sys
import numpy as np
P=Path(__file__).resolve().parent;F=P.parent/'stars';B=P/'edge17'
@lru_cache(maxsize=1)
def base():
    T=[tuple(map(int,l.split()))for l in (F/'tokens_17.txt').read_text().splitlines()];rows=[];degree=[];triples=[];gds=[]
    for c in struct.iter_unpack('<HHHH',(F/'rows_17.bin').read_bytes()):
        d=[T[j][0]for j in c];H=sum(v//4 for j in c for v in T[j][1:]);E=sum(v%4 for j in c for v in T[j][1:]);assert H%3==E%2==0
        h=H//3;e=E//2;g=60+2*h+e-sum(d)
        if 13<=g<=18 and d.count(16)<=1 and h+e<=12:rows.append(c);degree.append(d);triples.append(h);gds.append(g)
    stars={}
    for l in (F/'stars_17.txt').read_text().splitlines():
        d,w,ex,*t=map(int,l.split());k=d,tuple(t)
        if (d==16 and not ex) or d>=15 and all(d-1-sum(v//4+v%4 for v in T[z][1:])<8 for z in t):continue
        assert k not in stars or stars[k]==w;stars[k]=w
    R=np.asarray(rows);D=np.asarray(degree);G=np.asarray(gds);H=np.asarray(triples);ss=sorted(stars);dt=np.array([col[0]for col in ss]);W=np.array([stars[col]for col in ss]);A=np.full((len(ss),16),len(T),dtype=int)
    for i,(d,t) in enumerate(ss):A[i,:d]=t
    required=np.stack([(D==d).sum(axis=1)for d in range(6,17)],axis=1)
    return len(T),R,required,G,H,dt,W,A

@lru_cache(maxsize=1200)
def dom(n):
    nt,R,required,G,H,d,W,A=base();rr=np.flatnonzero((required<=np.array(n)).all(axis=1));ss=np.flatnonzero(np.asarray(n)[d-6]);
    while len(rr):
        m=np.zeros(nt+1,dtype=bool);m[R[rr]]=True;m[-1]=True;ss=ss[np.all(m[A[ss]],axis=1)];m[:]=False;m[A[ss]]=True
        keep=rr[np.all(m[R[rr]],axis=1)]
        if len(rr)==len(keep):break
        rr=keep
    return ss,rr

@lru_cache(maxsize=None)
def charge(filename):
    nt,R,req,G,H,D,W,A=base();n,th,ns,nr,den,num,y=json.loads((B/filename).read_text());n=tuple(n);st,rr=dom(n);assert (len(st),len(rr))==(ns,nr)
    ids=sorted(set(R[rr].flatten()));p=np.zeros(nt+1,dtype=np.int64);p[ids]=y[:len(ids)];alpha,beta,gamma=y[-3:];assert min(alpha,beta,gamma)>=0
    site=np.sum(p[A],axis=1)+gamma*(D==16);row=-np.sum(p[R],axis=1)-alpha*G-beta*H
    # Check the originating signed, bounded-column certificate with each state's actual upper bound.
    offset=len(ids);cost=0;dp={d:y[offset+i]for i,d in enumerate([d for d,k in enumerate(n,6)if k])};rc=y[-4]
    for d,q in dp.items():cost+=int(np.maximum(0,-q-site[st[D[st]==d]]).sum())*n[d-6]
    cost+=57*int(np.maximum(0,-rc-row[rr]).sum());cost+=max(0,den+sum(q*n[d-6]for d,q in dp.items())+57*rc-2*th*alpha-72*beta+gamma)
    assert cost==num
    return site,row,alpha,beta,gamma

def check(top,tag=None):
    nt,R,req,G,H,D,W,A=base();lower=19836-12*top;pool=[(b,tuple(n))for b,n in json.loads((B/'max18_inventory.json').read_text())if b>=lower*100000]
    if tag=='no16':pool=[(b,n)for b,n in pool if n[-1]==0]
    portfolio={tuple(n):c for n,c in json.loads((B/'portfolio_progress.json').read_text())};stats=Counter();openp=[];floor_hit=0
    for b,n in pool:
        st,rr=dom(n);valid=set(D[st]);degrees={d:z for d,z in enumerate(n,6)if z}
        if not len(rr) or not set(degrees)<=valid:stats['empty']+=1;continue
        moment=min(b//100000,sum(z*int(W[st[D[st]==d]].max())for d,z in degrees.items()));th=max(467,(19836-moment+11)//12)
        if th>top:stats['moment']+=1;continue
        record=portfolio.get(n);name=record[0]if record and len(record)==3 else None
        if not name:
            own=f'ports_18_{th}_n'+"-".join(map(str,n))+'.json';name=own if (B/own).exists()else None
        if name:
            sc,rc,alpha,beta,gamma=charge(name);lo=57*int(rc[rr].min())+sum(z*int(sc[st[D[st]==d]].min()) for d,z in degrees.items());hi=gamma-2*th*alpha-72*beta
            if lo>hi:
                if record and len(record)==3:assert [lo,hi]==record[1:]
                stats['signed']+=1;continue
        # A stronger finite model retains each compatible labelling of the six pairs of a row.
        pf=B/(f'pairs_18_{th}_n'+'-'.join(map(str,n))+'.json')
        if pf.exists():
            from seventeen_pairs import model
            ns,v_floor,ct,den,num,y=json.loads(pf.read_text());assert tuple(ns)==n and v_floor==th
            eq,N,ptr,ix,vals,ub,dims=model(n,th);assert list(dims)==ct and len(y)==N and min(y[eq:])>=0
            cost=0
            for j,m in enumerate(ub):
                paid=sum(int(vals[z])*y[int(ix[z])]for z in range(ptr[j],ptr[j+1]));cost+=m*max(0,(den if j==len(ub)-1 else 0)-paid)
            assert cost==num
            if num<den:stats['typed pairs']+=1;continue
        openp.append(n)
    print('maximum edges',top,'moment threshold',lower,'full profiles',len(pool),'certified',dict(stats),'open',len(openp),flush=True)
    if openp:print('examples',openp[:2],flush=True)
if __name__=='__main__':check(int(sys.argv[1]),sys.argv[2] if len(sys.argv)>2 else None)
