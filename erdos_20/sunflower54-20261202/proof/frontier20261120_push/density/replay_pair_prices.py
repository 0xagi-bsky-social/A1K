"""Check tight degree-profile prices without a numerical solver or numerical libraries."""
import json,sys
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations_with_replacement
from pair_shapes import types,signature,dissect,file,ROOT

@cache
def pair_ok(a,b,extra):
    if len(a)!=len(b):return False
    # Per b, greedily give each most demanding a the least adequate b-partner.
    buckets=defaultdict(list)
    for k,q in b:buckets[k].append(q)
    for k,p in sorted(a):
        ds=buckets[k]
        i=next((i for i,q in enumerate(ds) if p+q+k+extra>=30),None)
        if i is None:return False
        ds.pop(i)
    return True

def trim(counts,s):
    gs=list(counts);M={g:list(types(min(g,16),g==17)) for g in gs}
    def ports():
        ps={g:set(t for f,v in M[g] for t in f) for g in gs}
        possible=defaultdict(set);pairs=[]
        for g,h in combinations_with_replacement(gs,2):
            m,d=min(16,g),min(16,h)
            if g==h and counts[g]<2:continue
            index=defaultdict(list)
            for b in ps[h]:index[signature(b)].append(b)
            for a in ps[g]:
                if len(a)>m+d-18:continue
                for b in index[signature(a)]:
                    if (g!=h or a<=b) and pair_ok(a,b,int(s and g!=16 and h!=16)):
                        pairs.append((g,a,h,b));possible[g,a].add(h);possible[h,b].add(g)
        return possible,pairs
    for _ in range(15):
        pos,ps=ports();changed=False
        for g in gs:
            avail=tuple(n-int(d==g) for d,n in counts.items())
            @cache
            def match(options):
                # Distinct slots for the other sites. A fresh augmenting path
                # either assigns this neighbor or proves that assignment impossible.
                slots=[d for d,z in zip(gs,avail) for _ in range(z)]
                assigned={}
                def install(i,seen):
                    for k,d in enumerate(slots):
                        if k in seen or d not in options[i]:continue
                        seen.add(k)
                        if k not in assigned or install(assigned[k],seen):
                            assigned[k]=i;return True
                    return False
                return all(install(i,set()) for i in range(len(options)))
            keep=[(f,v) for f,v in M[g] if match(tuple(sorted([tuple(sorted(pos[g,t])) for t in f],key=lambda z:(len(z),z))))]
            changed|=len(keep)!=len(M[g]);M[g]=keep
        if not changed:break
    pos,pairs=ports()
    return M,pos,pairs

def check(path):
    n,s,scale,raw=json.loads(path.read_text())
    counts={d:x for d,x in enumerate(n[:10],6) if x}
    if s:counts[16]=1
    if n[10]-s:counts[17]=n[10]-s
    def freeze(z):return tuple(freeze(a) for a in z) if isinstance(z,list) else z
    weights={freeze(k):w for k,w in raw}
    at=lambda *key:weights.get(key,0)
    mu={m:at('mu',m) for m in counts if m<=9}
    assert min(mu.values(),default=0)>=0
    def price(g,t,h):return at(g,t,h if g>=10 and h<=9 else 0)
    models,possible,pairs=trim(counts,s)
    for g,t,h,u in pairs:assert price(g,t,h)+price(h,u,g)+at('quota',g,h)>=0
    for g,ms in models.items():
      cap=at('C',g)
      if g<=9:
        for f,v in ms:
            assert v*scale+sum(price(g,t,0) for t in f)+mu[g]*(v-21*g)<=cap
        continue
      allowed=set(ms)
      for l in file(min(16,g)).read_text().splitlines():
        d=min(g,16);f=list(map(int,l.split()));tag=dissect(f,d)
        if not tag or tag not in allowed or (d==16 and (tag[1]==1008)!=(g==17)):continue
        W=tag[1];sing=[sum(not a&b for a in f) for b in f];rep=[sum((a&b).bit_count()==2 for a in f) for b in f]
        choices=[]
        for x in range(max(f).bit_length()):
            rows=[i for i,r in enumerate(f) if r>>x&1]
            t=tuple(sorted((sum((f[i]&f[j]).bit_count()==2 for j in rows),d+sing[i]-rep[i]) for i in rows))
            opts=possible[g,t];cost=sum(3*(23-d-sing[i])+rep[i] for i in rows)
            a=[(m,price(g,t,m)-mu[m]*cost) for m in opts if m<=9]
            if any(h>9 for h in opts):a.append((0,price(g,t,0)))
            choices.append((sum(1<<i for i in rows),a))
        high=sum(z for h,z in counts.items() if h>9)
        def go(j,mask,used,val):
            if j==len(choices):
                if j-sum(used)<=high-1:assert val<=cap,(g,val,cap)
                return
            r,ls=choices[j]
            for m,z in ls:
                if not m:go(j+1,mask,used,val+z);continue
                if mask&r or used[m-6]>=counts[m]:continue
                used[m-6]+=1;go(j+1,mask|r,used,val+z);used[m-6]-=1
        go(0,0,[0]*4,W*scale)
    v=sum(z*at('C',g) for g,z in counts.items())
    for g,h in combinations_with_replacement(counts,2):
        p=at('quota',g,h);assert p>=0
        v+=p*(counts[g]*counts[h] if g!=h else counts[g]*(counts[g]-1)//2)
    return v,scale

def main():
    residual=json.loads((ROOT/'board_18/renewed_residual.json').read_text())
    cases=[(n,s) for w,n,s in residual if w>=13656*100000]
    assert len(cases)==4
    for n,s in cases:
        name='marked_price_'+'-'.join(map(str,n))+'_'+str(s)+'.json'
        val,scale=check(ROOT/name)
        print(n,s,val,'/',scale,flush=True)
        assert val<13656*scale
    print('all four exceptions excluded from the 515-edge branch')
if __name__=='__main__':main()
