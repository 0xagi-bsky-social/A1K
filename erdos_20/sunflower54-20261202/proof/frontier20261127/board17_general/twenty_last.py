"""Whole marked stars and oriented low-row tokens on the last 20-site inventory."""
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
import json,sys
from twenty_lowmarks import Q,P,B

def pair_graph(rs,site,special):
    if site<0:return ()
    graph={}
    for r in rs:
        if r>>site&1:
            v=[j for j in range(r.bit_length()) if j!=site and r>>j&1]
            a,b=v;graph.setdefault(a,set()).add(b);graph.setdefault(b,set()).add(a)
    unvisited=set(graph);components=[]
    while unvisited:
        x=next(iter(unvisited));part={x};front=[x]
        while front:
            t=front.pop()
            for y in graph[t]-part:part.add(y);front.append(y)
        unvisited-=part;ends=[a for a in part if len(graph[a])==1];signatures=[]
        for start in ends or part:
            for first in graph[start]:
                seq=[start];prev,cur=start,first
                while cur!=start:
                    seq.append(cur);nxt=graph[cur]-{prev}
                    if not nxt:break
                    prev,cur=cur,next(iter(nxt))
                signatures.append(tuple(int(bool(special>>q&1)) for q in seq))
        components.append((int(not ends),min(signatures)))
    return tuple(sorted(components))

def model(strong=False):
    tokens=[tuple(map(int,s.split())) for s in (Q/'next/tokens.txt').open()];idx={x:i for i,x in enumerate(tokens)}
    stars=defaultdict(list)
    for l in (Q/'next/all_links.txt').open():
        d,*rs=map(int,l.split())
        if d not in (3,13,14):continue
        span=max(rs).bit_length();at=[[] for _ in range(span)];rowtok=[]
        for i,r in enumerate(rs):
            overlaps=Counter(r&s for s in rs if s!=r)
            tag=(d,*sorted(4*overlaps[r^(1<<k)]+overlaps[1<<k] for k in range(span) if r>>k&1))
            rowtok.append(idx[tag])
            for k in range(span):
                if r>>k&1:at[k].append(i)
        stars[d].append((rs,rowtok,at,sum(B(tokens[t]) for t in rowtok)))
    columns=[];rhs={('N',3):5,('N',13):1,('N',14):14,('E',):-12468,('surplus',):-56*222}
    high_corners=set();low_corners=set();layout=set();pairids=list(combinations(range(4),2))
    for h in product(range(2),repeat=4):
        if sum(h[1:])>2:continue
        for e in product(range(4),repeat=6):
            if sum(h[1:])+sum(e[:3])>2:continue
            ee=dict(zip(pairids,e));tags=[];lower=[]
            for i in range(4):
                sides=[(j,ee[tuple(sorted((i,j)))]) for j in range(4) if j!=i]
                tag=tuple(sorted(4*h[j]+t for j,t in sides));tags.append(tag)
                lower.append(1+sum(h)-h[i]+sum(t for j,t in sides))
            for ds in ((3,14,14,14),(3,13,14,14)):
                tup=[(d,)+t for d,t in zip(ds,tags)]
                if any(t not in idx or not 0<=d-minimum<=10 for t,d,minimum in zip(tup,ds,lower)):continue
                singles=sum(ds)-4-3*sum(h)-2*sum(e)
                mates=55-singles-sum(e)-sum(h)
                if not 0<=mates<=20:continue
                q=idx[tup[0]];others=[]
                for j in (1,2,3):
                    code=1+sum(h)-h[0]-h[j]+ee[0,j];others.append((idx[tup[j]],code))
                lo=(q,any(v==13 for v in ds));row=(lo,tuple(sorted(others)))
                layout.add(row);low_corners.add(lo);high_corners.update(others)
    def column(c):
        columns.append(tuple(sorted(((k,v) for k,v in c.items() if v),key=lambda kv:str(kv[0]))))
    for lo,hi in sorted(layout):
        c=Counter();c['L',*lo]-=1
        for t,g in hi:c[('H',t,g,lo[1]) if strong else ('H',t,g)]-=1
        c['surplus',]=B(tokens[lo[0]])+sum(B(tokens[t]) for t,g in hi)-222;column(c)
    for rs,tok,at,w in stars[3]:
        # One possible high vertex of degree 13 may be used in this star.
        for mark in [-1]+list(range(len(at))):
            c=Counter();c['N',3]=1;c['E',]=c['surplus',]=-w;good=True
            for k,z in enumerate(at):
                typ=13 if k==mark else 14
                ident=pair_graph(rs,k,0 if mark<0 else 1<<mark) if strong else len(z)
                c['C',typ,ident]+=1
            for r,t in zip(rs,tok):
                lo=(t,mark>=0 and bool(r>>mark&1));good &= lo in low_corners;c['L',*lo]+=1
            if good:column(c)
    for d in (13,14):
        for rs,tok,at,w in stars[d]:
            choices=[]
            for z in at:
                group=tuple((tok[i],len(z)) for i in z)
                if z and all(v in high_corners for v in group):
                    choices.append((sum(1<<i for i in z),group))
            def go(k,used,marks,c):
                if k==len(choices) or marks==5:
                    if not strong:column(c);return
                    lo=[j for j,ids in enumerate(at) if ids and all(used>>k&1 for k in ids)]
                    # The union of selected rows does not uniquely identify the
                    # marked labels, so use the explicit assignment below.
                    lo=marked_labels.copy();M=sum(1<<j for j in lo);normal=[j for j in range(len(at)) if j not in lo]
                    if len(normal)>14:return
                    choices13=([-1] if len(normal)<14 else [])+normal if d==14 else [-1]
                    for u in choices13:
                        ct=Counter();ct['N',d]=1;ct['E',]=ct['surplus',]=-w
                        if d==13:
                            ct['highpair',()]-=14-len(normal)
                            for v in normal:ct['highpair',pair_graph(rs,v,M)]-=1
                        else:ct['highpair',pair_graph(rs,u,M)]+=1
                        for v in lo:
                            ct['C',d,pair_graph(rs,v,0 if u<0 else 1<<u)]-=1
                            for ii in at[v]:
                                on13=d==13 or (u>=0 and bool(rs[ii]>>u&1))
                                ct['H',tok[ii],len(at[v]),on13]+=1
                        column(ct)
                    return
                go(k+1,used,marks,c);mask,group=choices[k]
                if mask&used:return
                nxt=c.copy();nxt['C',d,len(group)]-=1
                for t,a in group:nxt['H',t,a]+=1
                marked_labels.append(label_for[k]);go(k+1,used|mask,marks+1,nxt);marked_labels.pop()
            marked_labels=[];label_for=[j for j,z in enumerate(at) if z and all((tok[i],len(z)) in high_corners for i in z)]
            c=Counter();c['N',d]=1;c['E',]=c['surplus',]=-w;go(0,0,0,c)
    return sorted(set(columns),key=str),rhs,len(layout)

def run(check,strong=False):
    cols,rhs,layouts=model(strong);trg=P/('twenty_last_strong_dual.json' if strong else 'twenty_last_dual.json')
    keys=sorted({k for c in cols for k,v in c},key=str)
    ineq={('E',),('surplus',)};num={k:i for i,k in enumerate(keys)}
    if check:
        def deep(v):return tuple(deep(t) for t in v) if isinstance(v,list) else v
        den,terms=json.loads(trg.read_text());ys={deep(k):y for k,y in terms}
    else:
        from scipy.optimize import linprog
        from scipy.sparse import coo_matrix
        import numpy as np
        I=[];J=[];V=[]
        for i,c in enumerate(cols):
            for k,v in c:I.append(i);J.append(num[k]);V.append(-v)
        a=coo_matrix((V,(I,J)),shape=(len(cols),len(keys))).tocsr()
        result=linprog([rhs.get(k,0) for k in keys],A_ub=a,b_ub=np.zeros(len(cols)),bounds=[(0,1) if k in ineq else (-3000,3000) for k in keys],method='highs',options={'threads':1})
        assert result.success,result.message
        print('layouts',layouts,'columns',len(cols),'prices',len(keys),'minimum',result.fun,flush=True)
        if result.fun>=-1e-6:return
        den=10**7;ys={k:round(den*y) for k,y in zip(keys,result.x) if round(den*y)}
        trg.write_text(json.dumps([den,list(ys.items())],separators=(',',':'))+'\n')
    assert den>0 and all(ys.get(k,0)>=0 for k in ineq)
    paid=sum(int(ys.get(k,0))*v for k,v in rhs.items())
    # Any solution uses 20 stars and 15 rows with a low point, hence 35 columns.
    short=max(0,max(-sum(ys.get(k,0)*v for k,v in c) for c in cols))
    print('exact contradiction numerator',paid+35*short,'scale',den,'column shortfall',short,flush=True)
    assert paid+35*short<0
if __name__=='__main__':run('--check' in sys.argv,'--strong' in sys.argv)
