"""Rebuild integer corner prices for all support profiles of a maximum-eight shore."""
from collections import Counter
import json
from shore_ports import ROOT,profiles,reduced,stars,rows
def main():
    sig=json.loads((ROOT/'shore_ports_8.json').read_text());old={(n,tuple(ns)):(status,cert) for n,ns,status,cert in sig}
    assert len(old)==len(sig)
    for n in range(11,15):
        stats=Counter()
        for ns in profiles(8,n):
            status,cert=old.pop((n,ns));stats[status]+=1
            if status=='open':continue
            if status=='score':
                assert sum(num*(3*d*d+6*(d*d//4)) for d,num in enumerate(ns,1))<2520
                continue
            T,F,R=reduced(8,n,ns);present=sorted({d for d,z in F})
            if status=='empty':
                assert not R or len(present)!=sum(bool(v) for v in ns)
                continue
            assert status=='integer'
            named=sorted({i for z in R for i in z});Y=[0]*(len(named)+len(present)+1)
            scale,charges,recorded=cert;assert type(scale)==int and scale>0
            for i,p in charges:assert type(p)==int and 0<=i<len(Y);Y[i]=p
            iy=dict(zip(named,Y));dy=dict(zip(present,Y[len(named):]));rowprice=Y[-1]
            excess=sum(20*max(0,dy[d]+sum(iy[i] for i in z)) for d,z in F)
            excess+=sum(20*max(0,rowprice-sum(iy[i] for i in z)) for z in R)
            excess+=max(0,scale-rowprice*20-sum(dy[d]*ns[d-1] for d in present))
            assert excess==recorded and excess<scale
        print('maximum 8 board',n,dict(stats),flush=True)
    assert not old
if __name__=='__main__':main()
