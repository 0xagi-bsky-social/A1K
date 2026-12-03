"""Possible blockers of the twentieth p-face after a reciprocal nine is fixed."""
from reciprocal56 import F,bit,all_automorphisms,im,setups,H
from itertools import combinations
from functools import cache
from collections import Counter
from missing19 import sf,solve
import sys,json
root=tuple(F)+tuple(t<<6 for t in F[1:]);missing=F[0]<<6;pb=1<<24
@cache
def domains(ix):
    q,marked=setups(19)[ix];fixed=[t|pb for t in root]+list(marked);edges=list(combinations(fixed,2));group=[g for g in all_automorphisms(root) if g[q]==q and {im(t,g) for t in marked}==set(marked)];ts=[bit(z) for k in range(1,5) for z in combinations(range(12),k)];ts=[t for t in ts if t in marked or not any(sf(t,a,b) for a,b in edges)]
    todo=set();ret=[]
    for i,u in enumerate(ts):
        for v in ts[i:]:
            if (u&v)!=(u&missing) or (u&v)!=(v&missing):continue
            if any(sf(u,v,r) for r in fixed if r!=u and r!=v):continue
            todo.add(tuple(sorted((u,v))))
    while todo:
        u,v=min(todo);orb={tuple(sorted((im(u,g),im(v,g)))) for g in group};assert orb<=todo;todo-=orb;ret.append((u,v,len(orb)))
    return ret
def model(ix,j,N):
    q,m= setups(19)[ix];u,v,weight=domains(ix)[j];a0=16-u.bit_count();n=20-u.bit_count()-v.bit_count()
    U=u|bit(range(12,a0));V=v|bit(range(a0,n));fixed=list(dict.fromkeys([pb|r for r in root]+list(m)+[U,V]))
    assert not any(sf(*z) for z in combinations(fixed,3))
    group=[];marks=set(m)
    for g in all_automorphisms(root):
        if g[q]!=q or {im(s,g) for s in marks}!=marks:continue
        if (im(u,g),im(v,g))==(u,v):group.append((g,False))
        if (im(u,g),im(v,g))==(v,u):group.append((g,True))
    @cache
    def rep(t):return canonical(t&4095,(t&bit(range(12,a0))).bit_count(),(t&bit(range(a0,n))).bit_count())
    @cache
    def canonical(t,h,k):return min((im(t,g),k if flip else h,h if flip else k) for g,flip in group)
    edges=list(combinations(fixed,2));Y=[];co=[];cap=[];idx={}
    for k in range(1,5):
        for z in combinations(range(n),k):
            t=bit(z)
            if not t&4095 or t in fixed or any(sf(t,a,b) for a,b in edges):continue
            used=sum((r&t)==t for r in fixed);vmax=(0,17,6,2,1)[k]-used
            if k==1 and used:vmax=min(vmax,8)
            if k in (2,3) and used:vmax=min(vmax,3 if k==2 else 1)
            if k==1 and z[0]>=12:vmax=min(vmax,16-used)
            vmax=min(vmax,1+sum(not(t&r) for r in root))
            if vmax<=0:continue
            code=rep(t);key=idx.setdefault(code,len(idx));Y.append(t);co.append(key)
            if key==len(cap):cap.append(vmax)
            else:assert cap[key]==vmax
    A={}
    def charge(cls,b):
        cls=tuple(sorted(cls.items()));assert b>=0
        if cls:A[cls]=min(A.get(cls,b),b)
    def cut(P,b):charge(Counter(co[i] for i,t in enumerate(Y) if P(t)),b)
    cut(lambda x:True,N-len(fixed))
    for k in (1,2,3):
        todo=set()
        for z in combinations(range(n),k):
            t=bit(z);key=rep(t)
            if key in todo:continue
            todo.add(key);requested=(0,17 if z[0]<12 else 16,6,2)[k];cut(lambda x:(x&t)==t,requested-sum((r&t)==t for r in fixed))
    for r in fixed:
        for s in {r&t for t in Y}:
            k=s.bit_count();b=(20,10,3,1)[k]-sum((r&f)==s for f in fixed)
            if k==1 and s!=pb:b=min(b,8-sum((r&f)==s for f in fixed if not f&pb))
            cut(lambda t:(r&t)==s,b)
    for a in (63,4032):
        cut(lambda t:(t&a).bit_count()<=1,20-sum((r&a).bit_count()<=1 for r in fixed if not r&pb))
    hit=set()
    for j,x in enumerate(Y):
        if x.bit_count()!=4 or co[j] in hit:continue
        hit.add(co[j]);lookup=set()
        for i,y in enumerate(Y):
            if x==y or co[i] in lookup or not any(sf(x,y,r) for r in fixed):continue
            lookup.add(co[i]);c=cap[co[i]];a=Counter({co[j]:c});a[co[i]]+=1;charge(a,c)
    return (len(cap),sorted(A.items()),cap,Counter(co),len(Y)),len(fixed)
def run(ix,N,mode):
    certs=[];fn=H/f'reciprocal-block-{N}-{ix}.json';old=json.loads(fn.read_text()) if mode=='check' else None;cases=domains(ix);print('blocked reciprocal charts',ix,len(cases),sum(r[2] for r in cases),flush=True)
    for j in range(len(cases)):
        m,n=model(ix,j,N);cert,cost=solve(m,old[j]['cert'] if old else None);doc=dict(j=j,geometry=list(cases[j]),fixed=n,variables=m[0],cert=cert,upper=n+cost)
        if mode=='check':assert doc==old[j]
        certs.append(doc)
    if mode!='check':fn.write_text(json.dumps(certs,separators=(',',':'))+'\n')
    print('blocked reciprocal caps',ix,Counter(r['upper'] for r in certs),flush=True)
if __name__=='__main__':
    if sys.argv[1]=='domains':
        for i,(q,x) in enumerate(setups(19)):print(i,q,x,len(domains(i)),flush=True)
    else:
        for ix in map(int,sys.argv[3:]):run(ix,int(sys.argv[2]),sys.argv[1])
