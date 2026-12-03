"""Integer join of the three- and four-central-row exterior hub marginals."""
from local15_price import *
from functools import cache
from itertools import product,permutations
@cache
def hub_domain(c):
 s=list(map(int,(HERE.parent/'stars/eligible_15.txt').read_text().splitlines()[c].split()))
 K=sum(1<<i for i in range(10) if sum(z>>i&1 for z in s)>=5)
 # Identify the four central labels intrinsically using the model's four highest degrees.
 assert K.bit_count()==4
 star=[(t,view(c,K,t)) for t in s if (t&K)==t]
 assert len(star) in (3,4)
 small={}
 for t,mask in star:
  A={tuple([42-sum(row),*row]) for row in tables()[c,t]}
  small[mask]=A
 ma,mb=sorted(small,key=lambda key:len(small[key]))[:2];base=ma&mb;xa=ma^base;xb=mb^base
 def comp(mask,x):return view(c,mask,x)
 def two(pos):
  return [j for j in range(16) if (j&pos)==j]
 mem=two(base);restr={}
 for mask in small:
  restr[mask]=[comp(mask,x) for x in range(16)]
 def projected(v,m):
  x=[0]*8
  for i,q in enumerate(restr[m]):x[q]+=v[i]
  return tuple(x)
 slot_groups=[[t,t|xa,t|xb,t|xa|xb] for t in mem]
 out=set()
 for A in small[ma]:
  for B in small[mb]:
   poss=[]
   for t,group in zip(mem,slot_groups):
    a0,a1=(A[comp(ma,t|j)] for j in [0,xa]);b0,b1=(B[comp(mb,t|j)] for j in [0,xb])
    if a0+a1!=b0+b1:break
    poss.append([(a0-b1+v,a1-v,b1-v,v) for v in range(max(0,b1-a0),min(a1,b1)+1)])
   if len(poss)<4:continue
   for blocks in product(*poss):
    flat=[0]*16
    for indices,vec in zip(slot_groups,blocks):
     for i,v in zip(indices,vec):flat[i]=v
    if any(projected(flat,m) not in tb for m,tb in small.items()):continue
    ok=True
    for mask in range(1,16):
     template=sum((view(c,K,r)&mask)==mask for r in s)
     counted=sum(v for j,v in enumerate(flat) if j&mask==mask)
     if counted+template>(0,16,6,2,1)[mask.bit_count()]:ok=False;break
    if ok:out.add(tuple(flat))
 syms=[tuple(view(c,K,sum(1<<p[j] for j in range(10) if x>>j&1)) for x in [sum(1<<j for i,j in enumerate([j for j in range(10) if K>>j&1]) if m>>i&1) for m in range(16)]) for p in autos(s)]
 reduced=set()
 for v in out:
  reduced.add(min(tuple(v[i] for i in pm) for pm in syms))
 return K,sorted(reduced),len(out),len(set(syms))
if __name__=='__main__':
 for c in map(int,sys.argv[1:]):
  K,vs,n,syms=hub_domain(c);f=HERE/f'hub15-{c}.json';f.write_text(json.dumps(vs,separators=(',',':'))+'\n')
  print('HUBS',c,K,n,len(vs),'hub automorphisms',syms,flush=True)
