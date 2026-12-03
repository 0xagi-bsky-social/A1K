"""Include every exterior row, with exact trace multiplicities and matching restrictions."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
import json,sys
from trace_vega import here,DEGREE,ALL,physical,solve

@lru_cache(None)
def capacities(t):
    K=physical(DEGREE)[t];n=max(K).bit_length();caps=Counter()
    for s in range(5):
        for c in combinations(range(n),s):
            X=sum(1<<v for v in c);M=sum(1<<i for i,r in enumerate(K) if not r&X)
            if M.bit_count()>11:continue
            h=sum(X&r==X for r in K)
            cap={0:56,1:15,2:6,3:2,4:1}[s]-(h if 0<s<4 else 0)
            assert cap>=0
            caps[M]+=cap
    return caps

def requirements(adj,b,a):
    cols=[i for i,v in enumerate(a) for _ in range(v)]
    data=defaultdict(lambda:[0,0]);blocked=0
    for z,i in enumerate(cols):
        if sum(x*y for x,y in zip(adj[i],b))==19 or sum(x*y for x,y in zip(adj[i],a)):
            blocked|=1<<z
    for i,v in enumerate(b):
        M=sum(adj[i][k]<<z for z,k in enumerate(cols));outside=v-a[i]
        if outside:
            h=int(sum(x*y for x,y in zip(adj[i],b))==20 and bool(M&~blocked))
            data[M][h]+=outside
    return tuple(sorted((M,f,q) for M,(f,q) in data.items())),blocked

@lru_cache(None)
def candidates(t,n,f,q):
    caps=capacities(t);r=[]
    for jc in combinations(range(DEGREE),n):
        m=sum(1<<j for j in jc);exact=caps[m]
        if exact<f:continue
        if exact<f+q and sum(bool(caps[m^(1<<j)]) for j in jc)<f+q-exact:continue
        r.append(m)
    return tuple(r)

def test(t,data,unavailable,budget):
    caps=capacities(t);todo=[]
    for m,f,q in data:
        opts=candidates(t,m.bit_count(),f,q)
        if not opts:return False
        todo.append((m,f,q,opts))
    todo.sort(key=lambda v:len(v[-1]));nodes=0
    def match(need):
        claimed={}
        def assign(k,seen):
            for j in need[k]:
                if j in seen:continue
                seen.add(j)
                if j not in claimed or assign(claimed[j],seen):claimed[j]=k;return True
            return False
        return all(assign(k,set()) for k in range(len(need)))
    def visit(pend,pieces,chosen):
        nonlocal nodes
        nodes+=1
        if nodes>budget:raise TimeoutError
        # Map every necessary missing-edge endpoint injectively. A bit in a partially
        # resolved cell is retained if some unblocked input label could map to it.
        usable=0
        for source,image in pieces:
            if source&~unavailable:usable|=image
        need=[]
        for m,target,count in chosen:
            shortage=count-caps[target]
            if shortage>0:
                options=[j for j in range(DEGREE) if target&usable&(1<<j) and caps[target^(1<<j)]]
                if len(options)<shortage:return False
                need.extend([options]*shortage)
        if need and not match(need):return False
        if not pend:return True
        m,f,q,vals=pend[0]
        for v in vals:
            pairs=[(s&m,x&v,s&~m,x&~v) for s,x in pieces]
            if any(s.bit_count()!=x.bit_count() for s,x,_,_ in pairs):continue
            out=[w for s,x,z,y in pairs for w in ((s,x),(z,y)) if w[0]];rest=[]
            for u,l,h,other in pend[1:]:
                nr=(u&m).bit_count();allowed=[y for y in other if (v&y).bit_count()==nr]
                if not allowed:break
                rest.append((u,l,h,allowed))
            else:
                rest.sort(key=lambda it:len(it[-1]))
                if visit(rest,out,chosen+[(m,v,f+q)]):return True
        return False
    try:return visit(todo,[(ALL,ALL)],[])
    except TimeoutError:return None

def run():
    models=json.loads((here/'vega_models.json').read_text());profs=json.loads((here/f'vega_profiles_{DEGREE}.json').read_text());cache={};counts=Counter();out=[]
    for (i,mu,nu,adj,bs),ps in zip(models,profs):
        stats=Counter()
        for j,a in ps:
            req,blocked=requirements(adj,bs[j],a)
            for t in range(len(physical(DEGREE))):
                key=t,req,blocked
                if key not in cache:cache[key]=test(*key,10000)
                ans=cache[key];stats[str(ans)]+=1
                if ans is not False:out.append([i,mu,nu,j,a,t,ans])
        print(i,mu,nu,dict(stats),flush=True);counts.update(stats)
    (here/f'full_traces_{DEGREE}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('total',sum(counts.values()),dict(counts),'distinct',len(cache),flush=True)
if __name__=='__main__':run()
