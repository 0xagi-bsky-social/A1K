"""Summed corner scores at both ends of a pair, indexed by its common rank-two link."""
from catalogue import P,physical
from collections import Counter,defaultdict
import json
def shape(edges):
    adj=defaultdict(set)
    for e in edges:
        vs=[i for i in range(e.bit_length()) if e>>i&1];a,b=vs
        adj[a].add(b);adj[b].add(a)
    components=[];unseen=set(adj)
    while unseen:
        v=unseen.pop();stack=[v];n=0;ends=0
        while stack:
            v=stack.pop();n+=1;ends+=len(adj[v])
            for w in adj[v]:
                if w in unseen:unseen.remove(w);stack.append(w)
        components.append((n,ends//2))
    return tuple(sorted(components))
def run():
    role={};samples={};stars={};Wmax={}
    for d in range(1,21):
        Wmax[d]=0
        for f in physical(d):
            n=max(f).bit_length();scores=[];ids=[]
            for r in f:
                fbr=Counter(x&r for x in f if x!=r);t=sum(v for k,v in fbr.items() if k.bit_count()==2)
                scores.append(3*(d+fbr[0])-t)
            W=sum(scores);Wmax[d]=max(W,Wmax[d])
            for j in range(n):
                bit=1<<j;which=[i for i,r in enumerate(f) if r&bit]
                if not which:continue
                typ=shape([f[i]^bit for i in which]);k=role.setdefault(typ,len(role));ids.append(k)
                key=(d,n,k);item=samples.setdefault(key,{})
                v=sum(scores[i] for i in which);item[W]=max(v,item.get(W,0))
            assert len(ids)==n
            key=(d,tuple(sorted(ids)));stars[key]=max(W,stars.get(key,0))
    with (P/'neighbor_values.txt').open('w') as out:
        for (d,n,k),opts in sorted(samples.items()):
            best=-1
            for W,v in sorted(opts.items(),reverse=True):
                if v>best:print(d,n,k,W,v,file=out);best=v
    with (P/'neighbor_centers.txt').open('w') as out:
        for (d,r),W in sorted(stars.items()):print(d,W,*r,file=out)
    (P/'neighbor_types.json').write_text(json.dumps([[k,typ] for typ,k in role.items()])+'\n')
    print('pair shapes',len(role),'center star histograms',len(stars),'raw neighbor classes',len(samples),'W maxima',Wmax,flush=True)
if __name__=='__main__':run()
