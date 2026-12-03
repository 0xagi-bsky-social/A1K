"""A finite reduction for 55 rows on 18 points of maximum degree fourteen."""
from itertools import combinations
from pathlib import Path
import ast,sys
here=Path(__file__).resolve().parent;old=here.parents[1]/'frontier20261127'
sys.path.insert(0,str(old/'finite'))
from two_twenty import FullShores
from encode import emit
class NearPair(FullShores):
    def __init__(self,n,t,endpoint):
        self.n=n;self.endpoint=endpoint;self.t=t
        self.groups=[range(2,21),range(21,20+t),range(20+t,n)]
    def normalize(self,family,v):
        a=list(map(set,family));degree=[sum(r.isdisjoint(s) for s in a) for r in a]
        i,j=next((i,j) for i in range(len(a)) for j in range(len(a)) if degree[i]==self.t and degree[j]==20 and a[i].isdisjoint(a[j]))
        A,B=a[i],a[j];rest=[r for m,r in enumerate(a) if m not in (i,j)]
        rows=[A,B]+[r for r in rest if r.isdisjoint(B)]+[r for r in rest if r.isdisjoint(A)]+[r for r in rest if r&A and r&B]
        cols=sorted(A)+sorted(B)+sorted(set(range(v))-A-B);matrix=[[q in r for q in cols] for r in rows]
        while True:
            before=[r[:] for r in matrix]
            for g in self.groups:matrix[g.start:g.stop]=sorted(matrix[g.start:g.stop],reverse=True)
            C=list(zip(*matrix))
            for lo,hi in ((0,4),(4,8),(8,v)):C[lo:hi]=sorted(C[lo:hi],reverse=True)
            matrix=[list(r) for r in zip(*C)]
            if matrix==before:break
        return [tuple(q for q,t in enumerate(r) if t) for r in matrix]
    def strengthen(self,w,inc,mask):
        A=[0,*self.groups[0]];B=[1,*self.groups[1]]
        for shore in (A,B):
            for i,j in combinations(shore,2):w.add(*mask[i,j])
        if not self.endpoint:return
        assert self.n==55 and len(inc[0])==18
        def value(x):return False if w.valuation is None else (w.valuation[abs(x)]==(x>0))
        def excess(bits,k):
            # The last output is forced true when at least k inputs are true.
            seq=[];count=0
            for lit in bits:
                count+=value(lit);new=[w.var(count>j) for j in range(min(k,len(seq)+1))]
                w.add(-lit,new[0])
                for j,x in enumerate(seq):
                    w.add(-x,new[j])
                    if j+1<len(new):w.add(-lit,-x,new[j+1])
                seq=new
            return seq[-1]
        heavy=[];Ahi=[];Bhi=[]
        for col in zip(*inc):
            w.add(-excess(col,15));w.add(-excess([-x for x in col],47))
            # The two counters force equivalence with degree >=14, given degree <=14.
            y=w.var(sum(value(x) for x in col)>=14);w.add(y,-excess(col,14))
            w.add(-y,-excess([-x for x in col],42));heavy.append(y)
            for g,k,features in [(A,9,Ahi),(B,9 if len(B)==20 else 8,Bhi)]:
                vals=[col[i] for i in g];w.add(-excess(vals,12))
                features.append(-excess([-x for x in vals],len(g)-k+1))
        w.add(-excess(heavy,10));w.add(-excess([-x for x in heavy],15))
        for group in (Ahi,Bhi):
            for i in range(len(group)):w.add(*(group[:i]+group[i+1:]))
        for a,b in combinations(range(18),2):
            both=[]
            for r in inc:
                y=w.var(value(r[a]) and value(r[b]));w.add(-r[a],-r[b],y);both.append(y)
            w.add(-excess(both,7))
        dis=[[] for _ in inc]
        for i,j in combinations(range(self.n),2):
            bits=mask[i,j];y=w.var(not any(value(x) for x in bits));w.add(*bits,y)
            for b in bits:w.add(-y,-b)
            dis[i].append(y);dis[j].append(y)
        for i in range(2,self.n):w.add(-excess(dis[i],21))
def main(mode):
    for t in (19,20):
        if mode=='control':
            src=[{i-1 for i in ast.literal_eval(l)} for l in (old/'literature/wood54_oeis.txt').open()]
            chosen=[r for r in src if max(r)<9][:20]+[r for r in src if min(r)>=9][:t]
            scheme=NearPair(len(chosen),t,False);emit(len(chosen),18,None,scheme.normalize(chosen,18),None,scheme,**{})
        else:
            scheme=NearPair(55,t,True);emit(55,18,here/f'55_20_{t}.cnf',None,None,scheme)
if __name__=='__main__':main(sys.argv[1])
