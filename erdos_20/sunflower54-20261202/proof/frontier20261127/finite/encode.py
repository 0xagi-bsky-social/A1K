"""Exact ordered four-slot formulation of sunflower avoidance on a finite set of labels."""
from pathlib import Path
from itertools import combinations
import argparse,ast,hashlib,os
def canonical(rows,v):
    rows=[tuple(x in row for x in range(v)) for row in rows]
    while True:
        old=rows
        rows=sorted(rows,reverse=True)
        cols=sorted(zip(*rows),reverse=True)
        rows=list(zip(*cols))
        if rows==old:break
    return [tuple(i for i,x in enumerate(row) if x) for row in rows]
class Writer:
    def __init__(self,out,witness):
        self.out=out;self.valuation=[False] if witness else None
        self.variables=0;self.clauses=0
    def var(self,value=False):
        self.variables+=1
        if self.valuation is not None:self.valuation.append(bool(value))
        return self.variables
    def add(self,*clause):
        if self.valuation is not None:
            assert any(self.valuation[abs(z)]==(z>0) for z in clause),(self.clauses,clause)
        self.clauses+=1
        if self.out:self.out.write(' '.join(map(str,clause))+' 0\n')
    def lex(self,left,right):
        prefix=None;equal=True
        for t,(a,b) in enumerate(zip(left,right,strict=True)):
            start=[] if prefix is None else [-prefix]
            self.add(*start,a,-b)
            if t+1==len(left):break
            if self.valuation is not None:equal=equal and self.valuation[a]==self.valuation[b]
            after=self.var(equal)
            self.add(*start,a,b,after);self.add(*start,-a,-b,after);prefix=after
def encode(n,v,w,witness=None,root=None,scheme=None):
    assert root is None or scheme is None
    family=(scheme.normalize(witness,v) if scheme else canonical(witness,v)) if witness is not None else None
    if family is not None:
        assert len(family)==len(set(family))==n and all(len(a)==4 for a in family)
    inc=[];slot=[]
    for i in range(n):
        row=family[i] if family is not None else ()
        inc.append([w.var(q in row) for q in range(v)])
        choices=[[w.var(bool(row) and row[t]==q) for q in range(v)] for t in range(4)];slot.append(choices)
        for t,block in enumerate(choices):
            w.add(*block)
            for a,b in combinations(block,2):w.add(-a,-b)
            for q,b in enumerate(block):
                w.add(-b,inc[i][q])
                if t<3:w.add(-b,*choices[t+1][q+1:])
        for q,b in enumerate(inc[i]):w.add(-b,*(block[q] for block in choices))
    if scheme:
        scheme.fix(w,inc)
        first_row,first_col=n,v
    elif root is None:
        for q,b in enumerate(inc[0]):w.add(b if q<4 else -b)
        first_row,first_col=0,0
    else:
        for i,row in enumerate(root):
            for q,b in enumerate(inc[i]):w.add(b if q in row else -b)
        for i in range(len(root),n):
            w.add(-inc[i][0])
            # Choose an empty internal six-point side using the established two-sided exclusion.
            w.add(*(inc[i][q] for q in range(7,v)))
        first_row,first_col=len(root),13
    for i in range(first_row,n-1):w.lex(inc[i],inc[i+1])
    for q in range(first_col,v-1):w.lex([x[q] for x in inc],[x[q+1] for x in inc])
    mask={}
    for i in range(n):
        for j in range(n):
            if i==j:continue
            m=[w.var(family is not None and family[i][t] in family[j]) for t in range(4)];mask[i,j]=m
            for t,b in enumerate(m):
                for q,a in enumerate(slot[i][t]):
                    w.add(-a,-b,inc[j][q]);w.add(-a,b,-inc[j][q])
            if i<j:w.add(*(-b for b in m))
    for i,j,k in combinations(range(n),3):
        bits=[]
        for u,a,b in ((i,j,k),(j,i,k)):
            for x,y in zip(mask[u,a],mask[u,b]):
                z=w.var(w.valuation is not None and w.valuation[x]!=w.valuation[y])
                w.add(-z,x,y);w.add(-z,-x,-y);bits.append(z)
        w.add(*bits)
    if scheme:scheme.strengthen(w,inc,mask)
    if root is not None:
        def thresholds(bits,maximum):
            state=[]
            for bit in bits:
                nxt=[w.var() for _ in range(min(maximum,len(state)+1))]
                w.add(-bit,nxt[0])
                for k,old in enumerate(state):
                    w.add(-old,nxt[k])
                    if k+1<len(nxt):w.add(-old,-bit,nxt[k+1])
                state=nxt
            return state
        for q in range(1,v):
            hi=16 if q<13 else 14
            z=thresholds([x[q] for x in inc],hi+1)
            w.add(-z[hi])
        dis={}
        for i,j in combinations(range(n),2):
            x=w.var();dis[i,j]=dis[j,i]=x;m=mask[i,j]
            for b in m:w.add(-x,-b)
            w.add(x,*m)
        for i in range(n):
            z=thresholds([dis[i,j] for j in range(n) if j!=i],21)
            w.add(-z[20])
            if i>=len(root):
                fixed=thresholds([dis[i,j] for j in range(len(root))],13)
                w.add(-fixed[12],-z[18])

def twenty_root():
    import sys
    path=Path(__file__).resolve().parents[2]/'frontier20261120_push'/'next'
    sys.path.insert(0,str(path))
    from catalogue import physical
    (star,)=physical(20)
    far=set(range(12));stack=[0];side={0}
    while stack:
        i=stack.pop()
        for r in star:
            if r>>i&1:
                for j in range(12):
                    if r>>j&1 and j not in side:side.add(j);stack.append(j)
    assert len(side)==6
    order=sorted(side)+sorted(far-side)
    root=[{0}|{1+j for j,v in enumerate(order) if r>>v&1} for r in star]
    assert sum(all(x<7 for x in row) for row in root)==10
    return root
def emit(n,v,path=None,witness=None,root=None,scheme=None):
    if not(n>=1 and v>=4):raise ValueError('positive row count and at least four labels required')
    if path:
        tmp=path.with_suffix(path.suffix+'.partial')
        with tmp.open('w',encoding='ascii',newline='\n') as f:
            f.write(' '*79+'\n');w=Writer(f,witness is not None);encode(n,v,w,witness,root,scheme)
            f.seek(0);f.write(f'p cnf {w.variables} {w.clauses}'.ljust(79)+'\n')
        tmp.replace(path)
    else:w=Writer(None,witness is not None);encode(n,v,w,witness,root,scheme)
    print('rows',n,'labels',v,'variables',w.variables,'clauses',w.clauses,'witness_checked',witness is not None,flush=True)
    if path:
        print('sha256',hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('rows',type=int);parser.add_argument('labels',type=int)
    parser.add_argument('--out',type=Path);parser.add_argument('--wood',action='store_true');parser.add_argument('--twenty',action='store_true');a=parser.parse_args()
    family=None
    if a.wood:
        source=Path(__file__).resolve().parents[1]/'literature'/'wood54_oeis.txt'
        family=[{i-1 for i in ast.literal_eval(l)} for l in source.read_text().splitlines()][:a.rows]
        assert max(map(max,family))<a.labels
    root=twenty_root() if a.twenty else None
    if root:assert family is None and a.rows==55 and a.labels>=13
    emit(a.rows,a.labels,a.out,family,root)
