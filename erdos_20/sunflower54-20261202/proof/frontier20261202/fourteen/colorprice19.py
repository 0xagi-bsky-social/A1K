"""Select and check integer prices for colored-row and marked common-link balance."""
from pathlib import Path
from collections import Counter
import json,subprocess,sys
import numpy as np
from scipy.sparse import coo_matrix,csr_matrix,hstack
from scipy.optimize import linprog
from prices import here,load,domain
def main(v,p,b,isolated=False):
    data=load(v);n,st,rr=data
    rr=rr[rr[:,0]>=1];data=(n,st,rr)
    if isolated:
        assert b==14
        rr=rr[rr[:,-1]<=1];data=(n,st,rr)
    live=domain(data,p)
    if live is None:
        print("empty compatibility domain",v,p,flush=True);return
    ii,jj=live;d=st[:,0];stars=st[ii];rows=rr[jj];raw=here.parents[1]/'frontier20261120_push/next'
    directory=here/('color_%s_%s_%s'%(v,'-'.join(map(str,p)),b)+('_isolated19' if isolated else '_degree19'));directory.mkdir(exist_ok=True)
    with (directory/'stars.txt').open('w') as f:
        for a in stars:print(*a[2:2+a[0]],file=f)
    np.savetxt(directory/'rows.txt',rows[:,1:5],fmt='%d')
    with (directory/'generate.log').open('w') as f:
        subprocess.run([here/'colored',str(v),str(b),str(p[b-9]),raw,directory/'stars.txt',directory/'rows.txt',directory/'bank.txt'],stdout=f,check=True)
    print((directory/'generate.log').read_text().strip(),flush=True)
    ts=np.loadtxt(raw/'tokens.txt',dtype=np.int32)[:,0];L=[];W=[];G=[];a=[];c=[];z=[];vocab={}
    def append(key,i,value):
        j=vocab.setdefault(key,len(vocab));a.append(i);c.append(j);z.append(value)
    for line in (directory/'bank.txt').open():
        g,w,*q=map(int,line.split());i=len(W);W.append(w);G.append(g-9)
        for t,k in Counter(q[:g]).items():append(('t',t),i,k)
        for q,k in Counter(q[g:]).items():append(('g',abs(q)),i,k if q>0 else -k)
    ns=len(W)
    for r in rows:
        i=len(W);W.append(0);G.append(6)
        h=sum(ts[r[1:5]]==b)
        for t,k in Counter(5*r[1:5]+h+1).items():append(('t',t),i,-k)
    A=coo_matrix((z,(a,c)),shape=(len(W),len(vocab)),dtype=np.int64).tocsr();del a,c,z
    gr=np.array(G);W=np.array(W)
    D=np.r_[np.zeros(ns,dtype=int),6*rows[:,0]]
    group=[np.flatnonzero(gr==g) for g in range(7)]
    if any(num and not len(ix) for num,ix in zip(p+(55,),group)):
        (directory/'certificate.json').write_text(json.dumps({'missing':True}));return
    off=coo_matrix((np.ones(len(W),dtype=np.int32),(np.arange(len(W)),gr)),shape=(len(W),7)).tocsr()
    M=hstack([A,csr_matrix(D[:,None]),off],format='csr');k=A.shape[1];del A
    co=np.r_[np.zeros(k),336,p,55];scale=100000;bounds=[(-80,80)]*k+[(-5,1)]+[(-10000,10000)]*7;used=set()
    for g in group:
        if len(g):used.update(g[np.linspace(0,len(g)-1,min(30,len(g)),dtype=int)])
    for it in range(160):
        ix=np.array(sorted(used),dtype=int)
        lp=linprog(co,A_ub=-M[ix],b_ub=-W[ix],bounds=bounds,options={'threads':1})
        assert lp.success,lp.message
        if lp.fun>12216-1.e-8:print('fractional',it,len(ix),lp.fun,flush=True);return
        pr=np.rint(lp.x[:k+1]*scale).astype(np.int64);res=W*scale-M[:,:k+1]@pr
        mx=[int(res[g].max()) if len(g) else 0 for g in group]
        U=336*int(pr[-1])+sum(x*y for x,y in zip(p+(55,),mx))
        if it%10==0:print(it,len(ix),U/scale,flush=True)
        if U<12216*scale:
            doc=dict(scale=scale,eta=int(pr[-1]),sites=v,spectrum=p,black=b,upper=U,prices=[[ty,int(t),int(pr[j])] for (ty,t),j in vocab.items() if pr[j]])
            (directory/'certificate.json').write_text(json.dumps(doc,separators=(',',':'))+'\n')
            print('strict',it,U-12216*scale,flush=True);return
        viol=res/scale-lp.x[k+1:][gr];fresh=set()
        for g in group:
            t=g[viol[g]>1e-8]
            if len(t):
                cnt=min(len(t),45);fresh.update(t[np.argpartition(viol[t],-cnt)[-cnt:]])
        fresh-=used
        if not fresh:print('no integer separation',flush=True);return
        used.update(fresh)
if __name__=='__main__':main(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),int(sys.argv[3]),len(sys.argv)>4 and sys.argv[4]=="isolated")
