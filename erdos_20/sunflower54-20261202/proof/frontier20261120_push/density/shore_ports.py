"""Match all four local point-link incidences of every member of an intersecting twenty."""
from collections import Counter,defaultdict
from itertools import product,combinations
from functools import cache
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parent
@cache
def stars(maxd,n):
    shapes=set();tokens=set()
    for d in range(1,maxd+1):
        if d==1:file=['7']
        else:
            path=ROOT/(f'all_low_{d}.txt') if d<=9 else ROOT.parent/'stars'/f'eligible_{d}.txt'
            file=path.read_text().splitlines()
        for l in file:
            f=list(map(int,l.split()))
            if max(f).bit_length()>n-1:continue
            if d==9 and all(a&b for a,b in combinations(f,2)):continue
            ts=[]
            for r in f:
                fibers=Counter(a&r for a in f if a!=r);xs=[1<<j for j in range(r.bit_length()) if r>>j&1]
                ts.append((d,*sorted(fibers[a]+4*fibers[r^a] for a in xs)))
            shapes.add((d,tuple(sorted(ts))));tokens.update(ts)
    tokens=sorted(tokens);lookup={t:i for i,t in enumerate(tokens)}
    return tokens,sorted((d,tuple(lookup[a] for a in ts)) for d,ts in shapes)
@cache
def rows(maxd,n,count=20):
    tok,st=stars(maxd,n);g=defaultdict(list)
    for i,(d,*p) in enumerate(tok):g[tuple(p)].append((d,i))
    ans=set();E=list(combinations(range(4),2))
    # Pair count plus twice the triple count is exactly the sum of four site degrees minus 23.
    for H in product(range(2),repeat=4):
        for vals in product(range(4),repeat=6):
            N=count+3+sum(vals)+2*sum(H)
            if N>4*maxd or 1+sum(vals)+sum(H)>14:continue
            ed={xy:v for xy,v in zip(E,vals)}
            pat=[tuple(sorted(4*H[j]+ed[min(i,j),max(i,j)] for j in range(4) if j!=i)) for i in range(4)]
            if any(p not in g for p in pat):continue
            for (a,i),(b,j),(c,l) in product(*(g[p] for p in pat[:3])):
                d=N-a-b-c
                if d<1 or d>maxd:continue
                for e,o in g[pat[3]]:
                    if e==d:ans.add(tuple(sorted((i,j,l,o))))
    return sorted(ans)
def profiles(k,n,count=20):
    def rec(d,rest,total,a):
        if d==k:
            if rest and total==rest*k:yield a+(rest,)
            return
        for j in range(rest+1):
            if (d+1)*(rest-j)<=total-d*j<=k*(rest-j):yield from rec(d+1,rest-j,total-d*j,a+(j,))
    yield from rec(1,n,4*count,())
def reduced(k,n,ns,count=20):
    T,F=stars(k,n);R=rows(k,n,count)
    F=[(d,z) for d,z in F if ns[d-1]]
    R=[z for z in R if all(c<=ns[d-1] for d,c in Counter(T[i][0] for i in z).items())]
    while F and R:
        av={i for z in R for i in z};F=[(d,z) for d,z in F if all(i in av for i in z)]
        av={i for d,z in F for i in z};new=[z for z in R if all(i in av for i in z)]
        if len(new)==len(R):break
        R=new
    return T,F,R
def price(k,n,ns,count=20):
    T,F,R=reduced(k,n,ns,count);present=sorted({d for d,z in F})
    if not R or len(present)!=sum(bool(x) for x in ns):return 'empty',None
    from scipy.sparse import coo_matrix
    from scipy.optimize import linprog
    import numpy as np
    inds=sorted({i for z in R for i in z});ind={i:j for j,i in enumerate(inds)};nt=len(ind)
    grp={d:nt+j for j,d in enumerate(present)};end=nt+len(grp);rows=end+1
    I=[];J=[];D=[];col=0
    for d,z in F:
        for i in z:I.append(ind[i]);J.append(col);D.append(1)
        I.append(grp[d]);J.append(col);D.append(1);col+=1
    for z in R:
        for i in z:I.append(ind[i]);J.append(col);D.append(-1)
        I.append(end);J.append(col);D.append(1);col+=1
    for d in present:I.append(grp[d]);J.append(col);D.append(-ns[d-1])
    I.append(end);J.append(col);D.append(-count)
    A=coo_matrix((D,(I,J)),shape=(rows,col+1)).tocsr();target=np.zeros(col+1);target[-1]=-1
    sol=linprog(target,A_eq=A,b_eq=np.zeros(rows),bounds=[(0,20)]*col+[(0,1)],method='highs')
    assert sol.success
    if sol.x[-1]>.99:return 'open',None
    for scale in [10000,1000000,100000000]:
        y=np.rint(sol.eqlin.marginals*scale).astype('int64');z=(A.T@y).astype('int64');z[-1]+=scale
        weight=20*np.maximum(z[:-1],0).sum()+max(z[-1],0)
        if weight<scale:return 'integer',[scale, [[i,int(x)] for i,x in enumerate(y) if x],int(weight)]
    return 'rounding',None
def main(k):
    out=[]
    for n in range(11,15):
        T,F=stars(k,n);R=rows(k,n);ps=list(profiles(k,n));c=Counter()
        print('board',n,'tokens',len(T),'star vectors',len(F),'rows',len(R),'profiles',len(ps),flush=True)
        for j,ns in enumerate(ps):
            # Global score bounds independent of the pair shapes.
            if sum(c*(3*d*d+6*(d*d//4)) for d,c in enumerate(ns,1))<2520:status,cert='score',None
            else:status,cert=price(k,n,ns)
            c[status]+=1;out.append([n,ns,status,cert])
        print(n,c,flush=True)
    (ROOT/f'shore_ports_{k}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main(int(sys.argv[1]))
