"""Finite slot formula anchored on two mutually disjoint full neighborhoods."""
from itertools import combinations
from pathlib import Path
import ast,sys
from encode import emit

class FullShores:
    def __init__(self,n,endpoint):
        assert n>=40
        self.n=n
        self.endpoint=endpoint
        self.groups=[range(2,21),range(21,40),range(40,n)]
    def normalize(self,family,v):
        source=list(map(set,family));degree=[sum(x.isdisjoint(y) for y in source) for x in source]
        i,j=next((i,j) for i,j in combinations(range(self.n),2) if degree[i]==degree[j]==20 and source[i].isdisjoint(source[j]))
        a,b=source[i],source[j];others=[x for k,x in enumerate(source) if k not in (i,j)]
        order=sorted(a)+sorted(b)+sorted(set(range(v))-a-b)
        rows=[a,b]+[x for x in others if x.isdisjoint(b)]+[x for x in others if x.isdisjoint(a)]+[x for x in others if x&a and x&b]
        assert len(rows)==len(source)
        arr=[[q in x for q in order] for x in rows]
        while True:
            before=[r[:] for r in arr]
            for g in self.groups:
                arr[g.start:g.stop]=sorted(arr[g.start:g.stop],reverse=True)
            cols=list(zip(*arr))
            for lo,hi in ((0,4),(4,8),(8,v)):cols[lo:hi]=sorted(cols[lo:hi],reverse=True)
            arr=[list(r) for r in zip(*cols)]
            if arr==before:break
        return [tuple(i for i,b in enumerate(r) if b) for r in arr]
    def fix(self,w,inc):
        v=len(inc[0])
        for i,allowed in ((0,set(range(4))),(1,set(range(4,8)))):
            for q,x in enumerate(inc[i]):w.add(x if q in allowed else -x)
        for side,g in enumerate(self.groups):
            for i in g:
                for k in (0,1):
                    block=inc[i][4*k:4*k+4]
                    if side==2 or side==k:w.add(*block)
                    else:
                        for b in block:w.add(-b)
            for i in range(g.start,g.stop-1):w.lex(inc[i],inc[i+1])
        for lo,hi in ((0,4),(4,8),(8,v)):
            for j in range(lo,hi-1):w.lex([r[j] for r in inc],[r[j+1] for r in inc])
    def strengthen(self,w,inc,mask):
        def val(b):
            if w.valuation is None:return False
            return w.valuation[abs(b)]==(b>0)
        def counter(bits,cap):
            state=[];total=0
            for b in bits:
                total+=val(b)
                nx=[w.var(total>j) for j in range(min(len(state)+1,cap))]
                w.add(-b,nx[0])
                for j,old in enumerate(state):
                    w.add(-old,nx[j])
                    if j+1<len(nx):w.add(-b,-old,nx[j+1])
                state=nx
            return state
        a=[0,*self.groups[0]];b=[1,*self.groups[1]]
        for shore in (a,b):
            for i,j in combinations(shore,2):w.add(*mask[i,j])
        if not self.endpoint:return
        min_d=self.n-49;max_d=16 if self.n==55 else 17
        highs=[]
        for label,col in enumerate(zip(*inc)):
            st=counter(col,max_d+1)
            w.add(-st[max_d]);highs.append(st[15])
            w.add(-counter([-x for x in col],self.n-min_d+1)[-1])
            for g in (a,b):w.add(-counter([col[i] for i in g],12)[-1])
        for i,j in combinations(highs,2):w.add(-i,-j)
        # Every site pair has degree at most six.
        for i,j in combinations(range(len(inc[0])),2):
            both=[]
            for row in inc:
                x=w.var(val(row[i]) and val(row[j]));w.add(-row[i],-row[j],x);both.append(x)
            w.add(-counter(both,7)[-1])
        # The graph maximum is twenty. In a neighborhood of size at most twenty
        # this is redundant only for the two distinguished vertices.
        dis=[[] for row in inc]
        for i,j in combinations(range(self.n),2):
            m=mask[i,j];x=w.var(not any(val(z) for z in m));w.add(*m,x)
            for z in m:w.add(-x,-z)
            dis[i].append(x);dis[j].append(x)
        for i in range(2,self.n):w.add(-counter(dis[i],21)[-1])

if __name__=='__main__':
    cmd=sys.argv[1];here=Path(__file__).resolve().parent
    if cmd=='control':
        rows=[{i-1 for i in ast.literal_eval(l)} for l in (here.parent/'literature/wood54_oeis.txt').read_text().splitlines()]
        chosen=[x for x in rows if max(x)<9][:20]+[x for x in rows if min(x)>=9][:20]
        assert len(chosen)==40
        emit(40,18,None,chosen,scheme=FullShores(40,False))
    else:
        n,v=map(int,sys.argv[1:3]);assert (n,v) in ((55,19),(56,18))
        emit(n,v,Path(sys.argv[3]),scheme=FullShores(n,True))
