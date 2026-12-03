"""Exhaust low physical stars using unpruned binary rows and reciprocal incidence words."""
from collections import Counter,defaultdict
from itertools import permutations
from pathlib import Path
import sys,struct
here=Path(__file__).resolve().parent
old=here.parents[1]/'frontier20261120_push'/'next'
T=[tuple(map(int,l.split())) for l in (old/'tokens.txt').open()]
tid={r:i for i,r in enumerate(T)};D=[r[0] for r in T];A=[sum(j//4 for j in r[1:]) for r in T]
U=[r[0]-1-A[i]-sum(j%4 for j in r[1:]) for i,r in enumerate(T)];W=[3*(d+u)-t for d,u,t in zip(D,U,A)]
rules=[tuple(map(int,l.split()[:4])) for l in (here.parent/'structure/opposite_pair_cases.txt').open()]
def coordinates(e):return tuple(1<<j for j in range(e.bit_length()) if e>>j&1)
def marked(K):
    for e in K:
        m={v:sum(int((f&e)==v)+4*int((f&e)==(e^v)) for f in K if f!=e) for v in coordinates(e)}
        yield tid[len(K),*sorted(m.values())],m
def run(n,m,small,h=61,new19=0):
    assert h in (59,60,61)
    if h==59:assert small==n-49
    pair_floor = n -(37 if h<=60 and (n==56 or m<=15) else 38)
    path=here.parent/('support/all55_cap18.bin' if n==55 else 'support26/all56_cap18.bin')
    rows=defaultdict(set);nrows=0
    for q in struct.iter_unpack('<4H',path.read_bytes()):
        ds=[D[i] for i in q]
        if min(ds)!=small or max(ds)>m or ds.count(16)>1 or sum(sorted(ds)[:2])<pair_floor:continue
        u=sorted((U[i] for i in q),reverse=True);g=n+1-sum(W[i] for i in q)//6
        if h==59 and sum(U[i] for i in q if D[i]!=small)+2*g>59:continue
        if sum(u[:3])+2*g>max(h,60) or sum(u[:2])>16 or u[0]>=9 and u[1]>=8:continue
        if h<=60 and u[1]>=8:continue
        if new19 and g==19 and (u[0]>=8 and u[1]>=7 and u[2]>=7 or new19==1 and u[0]>=10 and u[1]>=6 and u[2]>=6):continue
        if h==59 and g==19 and u[0]>=9 and u[1]>=7 and u[2]>=6:continue
        if any(g==h and u[0]>=a and u[1]>=b and u[2]>=c for a,b,c,h in rules):continue
        i=ds.index(small);rows[q[i]].update(permutations(q[:i]+q[i+1:]));nrows+=1
    needed={x for v in rows.values() for q in v for x in q}
    donors=set();shapes=[]
    for l in (old/'all_links.txt').open():
        degree,*K=map(int,l.split())
        if degree==small:shapes.append(K)
        if degree< pair_floor-small or degree>m:continue
        star=list(marked(K));members=set().union(*(set(w) for _,w in star))
        for b in members:
            slots=tuple(sorted((t,w[b]) for t,w in star if b in w))
            if len(slots)<=small and all(t in needed for t,c in slots):donors.add((degree,slots))
    from functools import lru_cache
    @lru_cache(None)
    def starts(degree,c,slots):
        return any(degree==g and len(word)==c and Counter(slots)<=Counter(word) for g,word in donors)
    live=[];rawgood=[];visits=0
    inventory=Counter()
    for idx,K in enumerate(shapes):
        multiplicity=Counter(v for e in K for v in coordinates(e));tables=[]
        for low,marks in marked(K):
            valid=set()
            for q in rows[low]:
                total=(A[low]+sum(A[i] for i in q))//3;assign=[]
                for (v,tag),t in zip(marks.items(),q):
                    reciprocal=4*(total-A[low])+tag%4
                    if total-A[t]!=tag//4 or reciprocal not in T[t][1:]:break
                    assign.append((v,t,reciprocal))
                else:valid.add(tuple(assign))
            tables.append(valid)
        if not all(tables):continue
        rawgood.append(idx);states={()}
        for choices in sorted(tables,key=len):
            nex=set()
            for prev in states:
                used={v:(degree,ports) for v,degree,ports in prev}
                for choice in choices:
                    visits+=1;temp=used.copy()
                    for v,t,c in choice:
                        before,parts=temp.get(v,(D[t],()))
                        word=tuple(sorted((*parts,(t,c))))
                        if before!=D[t] or not starts(D[t],multiplicity[v],word):break
                        temp[v]=(D[t],word)
                    else:
                        if sum(dd>=16 for dd,_ in temp.values())<=1:nex.add(tuple(sorted((v,dd,w) for v,(dd,w) in temp.items())))
            states=nex
            if not states:break
        if states:
            live.append(idx)
            if h==59:
                for state in states:inventory[idx,tuple(sorted(degree for _,degree,_ in state))]+=1
    print('members',n,'max',m,'marked degree',small,'raw rows',nrows,'physical roots',len(shapes),'rowwise candidates',rawgood,
          'partial assignments examined',visits,'complete reciprocal candidates',live,flush=True)
    if h==59:print('complete degree inventories',sorted(inventory.items()),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
