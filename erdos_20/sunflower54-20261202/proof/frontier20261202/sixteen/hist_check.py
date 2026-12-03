"""Enforce all multiplicities when the twelve neighbors of a sixteen-point have degree at most eleven."""
from collections import Counter,defaultdict
from functools import lru_cache
import sys
import numpy as np
from row_consistency import here,trial,all_roots,weight
from twelve_low import histograms


def run(i):
    sites,rows,edgecols=trial(i,11,True);root=all_roots()[i];W=sum(weight(root,r) for r in root)
    hi={}
    for l in (here/'twelve_low_high.txt').open():
        h,d,k,p,w,timeout=map(int,l.split());hi[h,d]=max(hi.get((h,d),0),w)
    stable=[{tuple([int(z[0]),*map(int,z[4::3])]):0 for z in a} for a in sites]
    for j,a in enumerate(sites):
        for z in a:
            k=tuple([int(z[0]),*map(int,z[4::3])]);stable[j][k]=max(stable[j][k],int(z[1]))
    for h,ds in enumerate(histograms()):
        degree=Counter(ds)
        if any((h,d) not in hi for d in degree if d>=12):
            print(i,h,'a requisite high star is absent',flush=True);continue
        possible=[];code={}
        stride=1;goal=0;values=sorted(degree)
        for d in values:code[d]=stride;goal+=stride*degree[d];stride*=degree[d]+1
        # Disjoint mixed-radix digits encode exact degree counts. Test each
        # digit before incrementing it to prevent carries.
        def advance(mask,d):
            a=code[d]
            if mask//a%(degree[d]+1)==degree[d]:return -1
            return mask+a
        for j,b in enumerate(stable):
            a=[]
            for z,w in b.items():
                d=z[0]
                if d not in degree:continue
                if j>=12:
                    if d<12:continue
                    w=min(w,hi.get((h,d),0))
                    if not w:continue
                a.append((w,*z))
            possible.append(a)
        initrows=[list(map(tuple,t.tolist())) for t in rows];nodes=0;feasible=0
        def rec(s,r):
            nonlocal nodes,feasible
            nodes+=1
            while True:
                before=sum(map(len,s))+sum(map(len,r))
                for e,views in enumerate(edgecols):
                    for k,(j,_,_,col) in enumerate(views):
                        ix=2+(col-4)//3
                        vals={z[ix] for z in s[j]};r[e]=[z for z in r[e] if z[k] in vals]
                        if not r[e]:return False
                    for k,(j,_,_,col) in enumerate(views):
                        ix=2+(col-4)//3;vals={z[k] for z in r[e]}
                        s[j]=[z for z in s[j] if z[ix] in vals]
                        if not s[j]:return False
                def dp(exceptj=-1):
                    memo={0:0}
                    for j,g in enumerate(s):
                        if j==exceptj:continue
                        cap={}
                        for t in g:cap[t[1]]=max(cap.get(t[1],0),t[0])
                        dst={}
                        for mask,w in memo.items():
                            for d,v in cap.items():
                                nxt=advance(mask,d)
                                if nxt>=0:dst[nxt]=max(dst.get(nxt,-1),w+v)
                        memo=dst
                    return memo
                top=dp().get(goal,-100000)
                if W+top<11952:return False
                for j,g in enumerate(s):
                    other=dp(j);s[j]=[z for z in g if W+z[0]+other.get(goal-code[z[1]],-100000)>=11952]
                    if not s[j]:return False
                if before==sum(map(len,s))+sum(map(len,r)):break
            pick=[(len(z),e) for e,z in enumerate(r) if len(z)>1]
            if not pick:feasible+=1;return True
            _,e=min(pick)
            for z in r[e]:
                new=r.copy();new[e]=[z]
                if rec(s.copy(),new):return True
            return False
        answer=rec(possible,initrows)
        print(i,h,'feasible relaxation',answer,'nodes',nodes,'complete passing',feasible,flush=True)
if __name__=='__main__':
    for a in sys.argv[1:]:run(int(a))
