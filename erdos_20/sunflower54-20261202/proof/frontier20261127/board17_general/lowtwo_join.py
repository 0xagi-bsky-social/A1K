"""Join complete link projections at every named site of a low pair of rows."""
from collections import Counter,defaultdict
from itertools import permutations, product
from pathlib import Path
import sys
P=Path(__file__).resolve().parent

def choices(corners,sites,shared):
    for perm in sorted(set(permutations(corners))):
        slots={s:t for s,t in zip(sites,perm)}
        rest=[slots[s] for s in sites if s!=shared]
        if rest==sorted(rest):yield slots

def join(ov,rich=False):
    R=15;S=113 if ov==1 else 51
    fg=R|S; pts=[p for p in range(fg.bit_length()) if (fg>>p)&1 and p]
    roots=[[p for p in pts if H>>p&1] for H in (R,S)]
    file=P/f'lowtwo_{"pair_" if rich else ""}frame{ov}.txt';bank=defaultdict(list)
    for ln in file.open():
        p,d,a,b,*v=map(int,ln.split());r=v[:d];assert len(r)==d and all(t>>p&1 for t in r)
        key=dict(zip((t for t in pts if t!=p),v[d:],strict=True)) if rich else {}
        if rich:a-=1;b-=1
        bank[p].append((d,a,b,tuple(r),key))
    assert all(bank[p] for p in pts)
    patterns=([((13,9),(14,10),(14,10)),((14,10),(14,10),(14,18)),((14,76),)*3] if ov==1 else [((14,10),(14,10),(14,73))])
    classes=defaultdict(lambda:[0,0,0,0,0]); trace_survivors=set()
    for i,A in enumerate(patterns):
        for j,B in enumerate(patterns):
            if j<i:continue
            ranges=[choices(pat,ss,1 if ov==2 else None) for pat,ss in zip((A,B),roots)]
            for ca,cb in product(*ranges):
                cm=[ca,cb]; key=(i,j,ca.get(1) if ov==2 else None,cb.get(1) if ov==2 else None)
                dom={};graphs={}
                for s in pts:
                    opts=[];g=[]
                    for d,a,b,r,pkeys in bank[s]:
                        if any((d,tag)!=c[s] for c,tag in zip(cm,(a,b)) if s in c):continue
                        opts.append(r);g.append(pkeys)
                    dom[s]=opts;graphs[s]=g
                if any(not v for v in dom.values()):continue
                codes={};rev={};gains={}
                for s,dd in dom.items():
                    gains[s]=[]
                    for t in pts:
                        if t==s:continue
                        ids=tuple((tuple(x for x in rr if x>>t&1),graphs[s][k].get(t,0)) for k,rr in enumerate(dd))
                        find=defaultdict(int)
                        for ix,val in enumerate(ids):find[val]|=1<<ix
                        codes[s,t]=ids;rev[s,t]=find
                    for rr in dd:
                        gains[s].append(tuple(sum(not (x & H & ((1<<s)-1)) for x in rr) if (H>>s)&1 else 0 for H in (R,S)))
                status=classes[key]
                selected={}
                def solve(mask,totals):
                    status[0]+=1
                    if any(t>34 for t in totals):return
                    if not mask:
                        if totals!=(34,34):return
                        status[1]+=1
                        trace=Counter({R:1,S:1})
                        for s,k in selected.items():
                            for x,v in Counter(dom[s][k]).items():
                                if x in trace:assert trace[x]==v
                                else:trace[x]=v
                        if sum(trace.values())>56:return
                        trace[0]=56-sum(trace.values());full=[a for a in trace if a.bit_count()==4]
                        for a in full:
                            if trace[a]!=1:return
                            m=sum(v for x,v in trace.items() if not (a&x))
                            if m>20:return
                            if m>=19 and any(sum(v for x,v in trace.items() if not(a&x) and x>>p&1)>11 for p in pts):return
                            for b in full:
                                if a>=b:continue
                                c=a&b
                                if any(x not in (a,b) and v and (a&x)==c==(b&x) for x,v in trace.items()):return
                        status[2]+=1
                        trace_survivors.add(tuple(sorted(trace.items())))
                        if status[2]==1:
                            witness=P/f'lowtwo_{"pair_" if rich else ""}survivor{ov}_{i}_{j}_{str(key[-2:])}.txt'
                            witness.write_text(repr(sorted(trace.items()))+'\n')
                        return
                    s=min(mask,key=lambda p:mask[p].bit_count());opts=mask[s]
                    while opts:
                        bit=opts&-opts;opts^=bit;k=bit.bit_length()-1;g=gains[s][k]
                        new=(totals[0]+g[0],totals[1]+g[1])
                        if max(new)>34:continue
                        other={p:z&rev[p,s].get(codes[s,p][k],0) for p,z in mask.items() if p!=s}
                        if any(not z for z in other.values()):continue
                        selected[s]=k;solve(other,new);del selected[s]
                solve({s:(1<<len(dd))-1 for s,dd in dom.items()},(0,0))
                print('case',ov,key,'sites',list(map(len,dom.values())),'nodes, consistent, final',status[:3],flush=True)
    print('overlap',ov,'totals',list(map(sum,zip(*classes.values()))) if classes else [0]*5,flush=True)
    with (P/f'lowtwo_{"pair_" if rich else ""}surviving_frames{ov}.txt').open('w') as out:
        for t in sorted(trace_survivors):
            print(*(x for m,n in t for x in (m,n)),file=out)

if __name__=='__main__':join(int(sys.argv[1]),'--pair' in sys.argv)
