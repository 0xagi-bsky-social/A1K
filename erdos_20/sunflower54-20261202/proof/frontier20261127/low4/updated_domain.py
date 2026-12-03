"""Recover row-level degree and reciprocal labeled-star possibilities at an actual small point."""
from collections import Counter,defaultdict
from itertools import permutations
from pathlib import Path
import sys,json
import numpy as np
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'support26'))
from corner_support import build,T,d,rep,singleton,old

def bits(x):
    while x:
        b=x&-x;yield b;x-=b

def labels(K,e):
    hits=Counter(e&f for f in K if f!=e)
    return {v:4*hits[e^v]+hits[v] for v in bits(e)}

def graph(K,v):
    edges=[e^v for e in K if v&e];components=[]
    while edges:
        mask=edges.pop();n=1
        while any(t&mask for t in edges):
            t=next(t for t in edges if t&mask);edges.remove(t);mask|=t;n+=1
        components.append((n,mask.bit_count()==n))
    return tuple(sorted(components))

def run(n,m,small,h=62,inventory=0):
    cap=(20 if n==55 else 19) if m in (15,16) else (19 if n==55 else 18)
    if h==60:cap=18 if n==56 else (20 if m==16 else 19)
    flag=(52 if m==17 else 51) if h==60 else (46 if m==17 else 45)
    if h in (58,59):
        if h==59:assert small==n-49
        cap=18 if n==56 or m in (14,17) else 19
        if h==58 and n==55 and m==15:cap=18
        flag=56 if m==17 else 55
    _,rows=build(n,m,7,0,cap,flag,True)
    us=np.sort(singleton[rows],axis=1)
    if h<=61:
        from corner_support import score
        g=n+1-score[rows].sum(1)//6
        if h==59:
            keep=(singleton[rows]*(d[rows]!=small)).sum(1)+2*g<=59
        else:
            keep=us[:,1:].sum(1)+2*g<=(60 if h==58 else h)
        rows=rows[keep];us=us[keep]
    rows=rows[(d[rows].min(1)==small)&(us[:,2]+us[:,3]<=16)&~((us[:,3]>=9)&(us[:,2]>=8))]
    if m==17:rows=rows[~((d[rows]!=17)&(singleton[rows]>=9)).any(1)]
    print('row multisets',len(rows),flush=True)
    full=[list(map(int,l.split())) for l in (old/'all_links.txt').open()]
    ids={tuple(t):i for i,t in enumerate(T.tolist())}
    shapes=[K for D,*K in full if D==small]
    yrows=defaultdict(set);needed=set()
    for R in rows:
        star,=np.where(d[R]==small)[0];x=int(R[star])
        for pts in permutations(map(int,np.delete(R,star))):
            yrows[x].add(pts)
    for t,rs in yrows.items():
        for r in rs:needed.update(r)
    coupons=defaultdict(set)
    for D,*K in full:
        if D<=small or D>m or 16<=D<m or (m==17 and D==15):continue
        if max(K).bit_length()>=cap:continue
        if not any(d[t]==D for t in needed):continue
        words=[labels(K,e) for e in K]
        ts=[ids[D,*sorted(w.values())] for w in words]
        for v in bits(np.bitwise_or.reduce(K).item()):
            ports=tuple(sorted((t,w[v]) for t,w in zip(ts,words) if v in w))
            if len(ports)<=small and all(t in needed for t,_ in ports):coupons[graph(K,v),D].add(ports)
    possible=[]
    for id,K in enumerate(shapes):
        verts=sorted({v for e in K for v in bits(e)})
        local=[]
        for e in K:
            marks=labels(K,e);v=list(marks);x=ids[small,*sorted(marks.values())]
            opts=set()
            for ts in yrows[x]:
                total=(int(rep[x])+sum(int(rep[t]) for t in ts))//3
                state=[]
                for y,t in zip(v,ts):
                    code=4*(total-int(rep[x]))+marks[y]%4
                    if total-int(rep[t])!=marks[y]//4 or code not in T[t,1:]:break
                    state.append((y,int(d[t]),t,code))
                else:opts.add(tuple(state))
            local.append(opts)
        if not all(local):continue
        shapes_at={v:graph(K,v) for v in verts}
        # Assign one actual degree and one physical marked star to each neighbor.
        # A partial assignment must be a submultiset of a complete donor incidence word.
        from functools import lru_cache
        @lru_cache(None)
        def fits(v,D,items):
            want=Counter(items)
            return any(want<=Counter(fullword) for fullword in coupons[shapes_at[v],D])
        profiles=Counter();count=0;example=None
        def dfs(pos,terms,history):
            nonlocal count,example
            if count and not inventory:return
            if pos==len(local):
                count+=1;example=[(v,terms[v][0]) for v in verts]
                if inventory:profiles[tuple(sorted(terms[v][0] for v in verts))]+=1
                if inventory==2:
                    print('clause frame',json.dumps(history),flush=True)
                return
            for row in local[pos]:
                cp=terms.copy()
                for v,degree,t,j in row:
                    oldD,ports=cp.get(v,(degree,()))
                    items=tuple(sorted((*ports,(t,j))))
                    if oldD!=degree or not fits(v,degree,items):break
                    cp[v]=(degree,items)
                else:
                    if sum(D>=16 for D,_ in cp.values())<=1:dfs(pos+1,cp,history+[[tuple(map(int,p)) for p in row]] if inventory==2 else [])
                if count and not inventory:return
        local.sort(key=len);dfs(0,{},[])
        if count:possible.append(id);print('possible projected root shape',id,'first neighbor degrees',example,flush=True)
        if inventory and profiles:
            for degseq,k in sorted(profiles.items()):print('neighbour degrees',id,*degseq,'port assignments',k,flush=True)
    print('full degree',small,'catalogue',len(shapes),'projected survivors',possible,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
