"""Simultaneous pointwise degree caps from both known stars at a low neighbor of p."""
import sys,re,ast
from collections import Counter
from itertools import permutations
from functools import cache
from pathlib import Path
from low_roles import common,shape,vertices
H=Path(__file__).resolve().parent
def union(F):
    out=0
    for r in F:out|=r
    return out
@cache
def matches(A,B):
    X=vertices(union(A));Y=vertices(union(B));res=[]
    if len(X)!=len(Y):return res
    for perm in permutations(Y):
        m=dict(zip(X,perm))
        if {sum(1<<m[i] for i in vertices(t)) for t in A}==set(B):res.append(m)
    return res
def run(N,d):
    templates=[]
    source=(H.parents[1]/'single18/complete_through15.txt').read_text().splitlines()
    if '--source2' in sys.argv:
        path=H.parents[2]/'frontier20261120_push/density'/f'all_low_{d}.txt'
        source=[str(d)+' '+l for l in path.read_text().splitlines()]
    for l in source:
        size,*F=map(int,l.split())
        if size!=d:continue
        weights={t:sum((t&z).bit_count() for z in F if t!=z) for t in F}
        for p in vertices(union(F)):
            if all(w+2*N+3<=2*d+42+3*bool(t>>p&1)+60 for t,w in weights.items()):
                A=common(F,p);templates.append((tuple(F),p,A,shape(A),weights))
    print('size',N,'degree',d,'marked forms',len(templates))
    for idx in range(11):
        K=tuple(map(int,(H.parent/f'first_{idx}.txt').read_text().split()))
        rem=Counter();stats=Counter()
        for q in vertices(union(K)):
            B=common(K,q);target=shape(B)
            for F,p,A,ty,weights in templates:
                if ty!=target:continue
                for m in matches(A,B):
                    stats['old']+=1
                    M={v:14 for v in vertices(union(F))};M[p]=17
                    for t in F:
                        if not t>>p&1:continue
                        u,v=vertices(t^(1<<p));r=(1<<q)|(1<<m[u])|(1<<m[v]);assert r in K
                        sing=7 if sum(not(f&r) for f in K)>=8 else 8
                        ab=6-sum((f&r&~(1<<q))==(r&~(1<<q)) for f in K)-sum(not(t0>>p&1) and t0>>u&1 and t0>>v&1 for t0 in F)
                        for some in (u,v):
                            base=sum(z>>m[some]&1 for z in K)+sum(not(z>>p&1) and z>>some&1 for z in F)
                            M[some]=min(M[some],base+sing+min(3,ab))
                    limits=[]
                    for t,w in weights.items():
                        if t>>p&1:
                            pair=sum(1<<m[v] for v in vertices(t^(1<<p)))
                            h=sum(not(f>>q&1) and f&pair==pair for f in K)
                            sigma=sum(not(f&(pair|1<<q)) for f in K)
                            cap=min(60,40+sigma+(14 if sigma>=8 else 15))
                        else:
                            h=0
                            if all(v in m for v in vertices(t)):h=int(sum(1<<m[v] for v in vertices(t)) in K)
                            cap=60
                        if w+h+2*N+3>2*d+sum(M[v] for v in vertices(t))+cap:break
                        limits.append(2*d+42+3*int(bool(t>>p&1))+cap-2*N-3-w-h)
                    else:
                        if '--budget' in sys.argv and N==56:
                            from low_budget import budget
                            if not budget(K,q,F,p,m,M,limits,roles[idx]):continue
                        if '--joint' in sys.argv:
                            from saturated_joint import check
                            if not check(K,q,F,p,m):continue
                        if '--triple' in sys.argv:
                            from triple_center import align
                            if not align(K,q,F,p,m,M,limits):continue
                        if '--rows' in sys.argv:
                            print('align',N,d,idx,q,F,p,sorted(m.items()),M,limits)
                        rem[q]+=1;stats['pass']+=1
        print('root',idx,'prior alignments',stats['old'],'survived',stats['pass'],'sites',dict(rem),flush=True)
        if '--root0' in sys.argv and idx==0:break
if __name__=='__main__':
    if '--budget' in sys.argv:
        raw=(H/'LOW_PARTNER_EDGES.log').read_text().split('size 56')[1]
        roles={int(i):set(ast.literal_eval(z)) for i,z in re.findall(r'root (\d+) .*sites (\{.*?\})',raw)}
        assert len(roles)==11
        run(56,8)
    elif '--joint' in sys.argv:run(55,7)
    elif '--rows' in sys.argv:run(56,8)
    else:run(55,6);run(55,7);run(56,8)
