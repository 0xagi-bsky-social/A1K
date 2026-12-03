"""Disjoint-pair normal form on eighteen labels for the 55- and 56-member thresholds."""
from itertools import combinations
from pathlib import Path
import ast
import sys
from encode import emit

class Paired:
    def __init__(self,n,full_pairs=0):
        self.n=n
        self.pairs=n//2
        self.full_pairs=full_pairs

    def normalize(self,family,v):
        # This path is used only by the two explicit controls, each with given shores.
        left=[set(x) for x in family if max(x)<9]
        right=[set(x) for x in family if min(x)>=9]
        assert len(left)==len(right)==self.pairs
        pairs=list(zip(left,right))
        a,b=pairs[0]
        columns=sorted(a)+sorted(b)+sorted(set(range(v))-a-b)
        rows=[[q in r for q in columns] for edge in pairs for r in edge]
        while True:
            old=[r[:] for r in rows]
            for i in range(1,self.pairs):
                rows[2*i:2*i+2]=sorted(rows[2*i:2*i+2],reverse=True)
            bounds=sorted({1,max(1,self.full_pairs),self.pairs})
            for lo,hi in zip(bounds,bounds[1:]):
                pairs=sorted((rows[2*i:2*i+2] for i in range(lo,hi)),reverse=True)
                rows[2*lo:2*hi]=[r for pair in pairs for r in pair]
            cols=list(zip(*rows))
            for lo,hi in ((0,4),(4,8),(8,v)):
                cols[lo:hi]=sorted(cols[lo:hi],reverse=True)
            rows=[list(r) for r in zip(*cols)]
            if rows==old:break
        return [tuple(i for i,b in enumerate(row) if b) for row in rows]

    def fix(self,w,inc):
        for i in range(2):
            for q,b in enumerate(inc[i]):w.add(b if 4*i<=q<4*i+4 else -b)
        for i in range(self.pairs):
            l,r=inc[2*i:2*i+2]
            for a,b in zip(l,r):w.add(-a,-b)
            if i:w.lex(l,r)
        bounds=sorted({1,max(1,self.full_pairs),self.pairs})
        for lo,hi in zip(bounds,bounds[1:]):
            for i in range(lo,hi-1):
                w.lex(inc[2*i]+inc[2*i+1],inc[2*i+2]+inc[2*i+3])
        for lo,hi in ((0,4),(4,8),(8,len(inc[0]))):
            for j in range(lo,hi-1):w.lex([r[j] for r in inc],[r[j+1] for r in inc])

    def strengthen(self,w,inc,mask):
        if self.n==54:return
        def value(lit):
            return w.valuation is not None and w.valuation[abs(lit)]==(lit>0)
        def atmost(bits,cap):
            # Forward unary counter. A true overflow always violates its last unit.
            prev=[];total=0
            for x in bits:
                total+=int(value(x))
                cur=[w.var(total>j) for j in range(min(len(prev)+1,cap+1))]
                w.add(-x,cur[0])
                for k,a in enumerate(prev):
                    w.add(-a,cur[k])
                    if k+1<len(cur):w.add(-x,-a,cur[k+1])
                prev=cur
            if len(prev)>cap:w.add(-prev[cap])
        dis=[[] for _ in inc]
        for i,j in combinations(range(self.n),2):
            row=mask[i,j];x=w.var(not any(value(t) for t in row))
            w.add(x,*row)
            for t in row:w.add(-x,-t)
            dis[i].append(x);dis[j].append(x)
        for i,neighbors in enumerate(dis):
            atmost(neighbors,20)
            minimum=20 if i<2*self.full_pairs else (12 if self.n==56 else 11)
            if self.n==40:minimum=20
            atmost([-x for x in neighbors],len(neighbors)-minimum)
        if self.n==40:return
        for col in zip(*inc):
            atmost(col,16 if self.n==56 else 17)
            if self.n==56:atmost([-x for x in col],48)

if __name__=='__main__':
    h=Path(__file__).resolve().parent
    if sys.argv[1]=='control':
        fam=[{x-1 for x in ast.literal_eval(l)} for l in (h.parent/'literature/wood54_oeis.txt').open()]
        emit(54,18,witness=fam,scheme=Paired(54))
        fam=[f for f in fam if max(f)<9][:20]+[f for f in fam if min(f)>=9][:20]
        emit(40,18,witness=fam,scheme=Paired(40,3))
    else:
        n=int(sys.argv[1]);assert n in (55,56)
        emit(n,18,Path(sys.argv[2]),scheme=Paired(n,3 if n==56 else 0))
