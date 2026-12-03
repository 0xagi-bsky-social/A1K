"""Colored reciprocal pair graphs matching all low links and one distinguished high."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
import json,sys,warnings
import nineteen_marks as plain
from twenty_lowmarks import P,Q,B

def load():
    ts=[tuple(map(int,l.split())) for l in (Q/'next/tokens.txt').open()]
    O=[tuple(map(int,l.split())) for l in (P/'low_oriented.txt').open()]
    bank=defaultdict(list)
    with (P/'nineteen_color_bank.txt').open() as f:
        for line in f:
            v=list(map(int,line.split()));w,kind,d,span=v[:4];cur=4
            if kind==0:
                use=v[cur];cur+=1;t=tuple(v[cur:cur+d]);ports=tuple(v[cur+d:])
                bank[kind,d].append((w,span,use,t,ports));continue
            use,high=(v[cur],v[cur+1]) if kind==1 else (-1,-1)
            if kind==1:cur+=2
            size=v[cur];cur+=1;marks=[]
            for j in range(size):
                g,n=v[cur:cur+2];cur+=2;marks.append((g,tuple(v[cur:cur+n])));cur+=n
            bank[kind,d].append((w,span,use,high,tuple(marks),tuple(v[cur:])))
    return ts,bank,O

def model(hist,data,root=None):
    ts,bank,O=data
    n={d:h for d,h in enumerate(hist,3) if h};low={d:h for d,h in n.items() if d<=6}
    L=sum(low.values());H=19-L
    root=root or min((d for d in n if d>=7),key=lambda d:(n[d],d))
    other={d:h-int(d==root) for d,h in n.items()};layouts=[];goodlow=set();hit=defaultdict(set)
    def freeze(c):return tuple(sorted((k,v) for k,v in c.items() if v))
    for row in O:
        t=row[0];m=ts[t][0];degrees=[ts[row[i]][0] for i in (1,3,5)]
        if not n.get(m) or any(n.get(q,0)<num for q,num in Counter(degrees).items()):continue
        for a in (-1,0,1,2):
            if a>=0 and degrees[a]!=root:continue
            left=Counter(degrees)
            if a>=0:left[root]-=1
            if any(other.get(q,0)<num for q,num in left.items()):continue
            flag=a>=0;c=Counter();c['L',t,flag]-=1;goodlow.add((t,flag));s=B(ts[t])
            for j,(u,k) in enumerate(zip(row[1::2],row[2::2])):
                special=j==a;c['H',m,u,k,flag,special]-=1;hit[u,k,flag,special].add(m);s+=B(ts[u])
            c['s',]=s-222;layouts.append(freeze(c))
    sites={}
    def site(c,w):
        k=freeze(c);sites[k]=max(w,sites.get(k,0))
    for d in low:
        for w,span,present,rows,ports in bank[0,d]:
            if span>H or (not present and span>=H):continue
            c=Counter();c['N',d]=1;good=True
            for u in rows:
                t,f=divmod(u,2)
                if (t,f) not in goodlow:good=False;break
                c['L',t,f]+=1
            if not good:continue
            for v in ports:
                g,who=divmod(v,2);c['C',d,who,g]+=1
            site(c,w)
    for d in n:
        if d<7:continue
        for kind in (1,2):
            if (kind==1 and other[d]==0) or (kind==2 and d!=root):continue
            sp=(kind==2)
            for w,span,present,highshape,marks,edges in bank[kind,d]:
                normal=span-len(marks)
                if len(marks)>L or normal>H-1 or (kind==1 and not present and normal>=H-1):continue
                opts=[]
                for g,rows in marks:
                    cand=set(low)
                    for v in rows:
                        t,on=divmod(v,2);cand &=hit[t,len(rows),on,sp]
                    if not cand:break
                    opts.append(cand)
                if len(opts)<len(marks):continue
                base=Counter()
                if sp:
                    base['root',root]=1;base['pair',0]-=H-1-normal
                    for g in edges:base['pair',g]-=1
                else:base['N',d]=1;base['pair',highshape]+=1
                for labels in product(*opts):
                    if any(v>low[k] for k,v in Counter(labels).items()):continue
                    c=base.copy()
                    for m,(g,rows) in zip(labels,marks):
                        c['C',m,sp,g]-=1
                        for v in rows:
                            t,f=divmod(v,2);c['H',m,t,len(rows),f,sp]+=1
                    site(c,w)
    cols=list(set(layouts))+[tuple(list(k)+[(('e',),-w),(('s',),-w)]) for k,w in sites.items()]
    rhs={('N',d):v for d,v in other.items()};rhs['root',root]=1;rhs['s',]=-12432;rhs['e',]=-12468
    return cols,rhs,19+sum(d*v for d,v in low.items()),len(set(layouts))

def main():
    warnings.filterwarnings('ignore',message='Unrecognized options')
    T=int(sys.argv[1]) if len(sys.argv)>1 else 1;R=int(sys.argv[2]) if len(sys.argv)>2 else 0
    file=P/f'nineteen_color_{R}_{T}.jsonl';seen={tuple(h) for h,r in map(json.loads,file.open())} if file.exists() else set()
    already={tuple(h) for p in P.glob('nineteen_marks_*_*.jsonl') for h,r in map(json.loads,p.open()) if r[0]=='closed'}
    H=json.loads((P/'nineteen_profiles_open.json').read_text())
    dat=load();plain.model=model
    if '--check' in sys.argv:
        for h,r in map(json.loads,file.open()):
            if r[0]=='closed':assert plain.run(h,dat,r[-1])[:6]==r[:6]
        print('replayed',len(seen));return
    for h in sorted(H,key=lambda a:(sum(x*x for x in a),a),reverse=True):
        code=sum(v*17**i for i,v in enumerate(h));key=tuple(h)
        if code%T!=R or key in seen or key in already:continue
        r=plain.run(h,dat)
        with file.open('a') as f:print(json.dumps([h,r],separators=(',',':')),file=f)
        seen.add(key);print(len(seen),h,r[:6],flush=True)
if __name__=='__main__':main()
