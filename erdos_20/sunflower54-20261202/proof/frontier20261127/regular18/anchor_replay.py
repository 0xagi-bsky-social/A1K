"""Construct each verified rooted-price domain anew and replay its complete integer inequalities."""
from collections import Counter,defaultdict
from pathlib import Path
from itertools import permutations
import json,sys,subprocess
p=Path(__file__).resolve().parent
def parse():
    data={};name={};info={}
    for line in (p/'row_flags.txt').open():
        s=list(map(int,line.split()));d,i,w,span=s[:4];rows=[]
        for j in range(4,len(s),20):
            flags=tuple(sorted({tuple(s[k:k+3]) for k in range(j+2,j+20,3)}))
            tag=(d,s[j+1],flags);t=name.setdefault(tag,len(name));info[t]=tag;rows.append((s[j],t))
        data[d,i]=(w,span,rows)
    return data,info

def graph(es):
    comps=[]
    for edge in es:
        inc=edge;ct=1;other=[]
        for m,n in comps:
            if m&edge:inc|=m;ct+=n
            else:other.append((m,n))
        comps=other+[(inc,ct)]
    return tuple(sorted((m.bit_count(),n==m.bit_count()) for m,n in comps))

def all_ports(rows,span):
    for v in range(17):
        bit=1<<v;inside=[(j,m^bit,t) for j,(m,t) in enumerate(rows) if m&bit]
        yield v,graph([m for j,m,t in inside]),inside,tuple(sorted(t for m,t in rows if not m&bit))

def scope(data,info,case,W):
    shore=p.parent/'shore18';ns=list(map(int,(shore/f'allowed_{case}.txt').read_text().splitlines()[0].split()))
    U={d:max(w for (g,i),(w,n,ts) in data.items() if g==d and (d!=13 or w<=W)) for d,v in enumerate(ns) if v}
    slack=sum(ns[d]*u for d,u in U.items())-11928
    B={tuple(map(int,x.split())) for x in (p/'floor545'/f'case{case}_w{W}.txt').read_text().splitlines()}
    roots={int(x) for x in (p/'floor545'/f'roots_{case}.txt').read_text().split()}
    links={s:v for s,v in data.items() if s in B and v[0]<=U[s[0]] and U[s[0]]-v[0]<=slack and (s[0]!=13 or v[0]!=W or s[1] in roots)}
    best={}
    for (d,i),(w,n,rr) in links.items():
        for r,t in rr:best[t]=max(w,best.get(t,0))
    seq=[f'{slack} {len(best)}',' '.join(map(str,ns)),' '.join(str(U.get(d,0)) for d in range(14))]
    for t,w in best.items():
        d,b,ops=info[t];seq.append(' '.join(map(str,[t,d,b,w,len(ops),*(z for x in ops for z in x)])))
    text=subprocess.check_output(['/tmp/sun18_opposite_n27'],input='\n'.join(seq)+'\n',text=True)
    faces={tuple(map(int,line.split())) for line in text.splitlines()}
    return ns,U,links,faces

def verify(record,scope,literal):
    c=record['case'];g=record['degree' if literal else 'center_degree'];i=record['id' if literal else 'center_index'];scale=record['scale']
    ns,U,links,faces=scope;W,span,home=links[g,i];counts=Counter(t for r,t in home);slack=sum(ns[d]*u for d,u in U.items())-11940
    other=ns.copy();other[g]-=1
    x={int(t):z for t,z in record['exterior'].items()}
    if literal:
        a={(j,t):v for j,t,v in record['anchored']};b={int(r):v for r,v in record['role_price'].items()}
    else:
        a={int(t):v for t,v in record['interior'].items()};b={tuple((n,cyc) for n,cyc in shape):v for shape,v in record['role_price']}
    roles=Counter();r_ids={};r_item={}
    for v,sh,edges,blank in all_ports(home,span):
        key=(sh,tuple(j for j,m,t in edges),tuple(bool(edges[a][1]&edges[b][1]) for a in range(len(edges)) for b in range(a)))
        r=r_ids.setdefault(key,len(r_ids)) if literal else sh;roles[r]+=1;r_item[r]=(sh,edges)
    assert set(roles)==set(b) and sum(roles.values())==17
    partners=defaultdict(set);anchor_options=defaultdict(set)
    for face in faces:
        for t in set(face)&set(counts):
            tail=list(face);tail.remove(t);anchor_options[t].add(tuple(tail));partners[t].update(tail)
    maxh={};w1=set();ins=set();outs=set()
    for (d,k),(w,n,raw) in links.items():
        if not other[d] or U[g]-W+U[d]-w>slack:continue
        for v,sh,seen,ext in all_ports(raw,n):
            if v>n:break
            for r,(rank,targets) in r_item.items():
                if rank!=sh:continue
                if literal:
                    perms=permutations(range(len(seen)))
                    for perm in perms:
                        if any(bool(seen[perm[u]][1]&seen[perm[vv]][1])!=bool(targets[u][1]&targets[vv][1]) for u in range(len(perm)) for vv in range(u)):continue
                        vals=tuple(sorted((j,seen[perm[h]][2]) for h,(j,m,t) in enumerate(targets)))
                        if not all(t in partners[home[j][1]] for j,t in vals):continue
                        w1.add((d,r,w,vals,ext))
                else:w1.add((d,r,w,tuple(sorted(t for j,m,t in seen)),ext))
    for d,r,w,aa,bb in w1:
        z=scale*w-b[r]+sum(a[t] for t in aa)+sum(x[t] for t in bb)
        maxh[d]=max(z,maxh.get(d,z));ins.update(aa);outs.update(bb)
    assert ins==set(a) and outs==set(x)
    assert len(w1)==record['ports' if literal else 'port_columns']
    standalone=[f for f in faces if set(f)<=outs]
    low=min(sum(x[t] for t in f) for f in standalone);floor={};num=0
    for j,(mask,t) in enumerate(home):
        mapped=[tuple((j,v) for v in tail) if literal else tail for tail in anchor_options[t]]
        legal=[tail for tail in mapped if set(tail)<=ins];key=j if literal else t
        if key not in floor:num+=len(legal)
        floor[key]=min(sum(a[v] for v in tail) for tail in legal)
    assert len(standalone)==record['ordinary_rows'] and num==record['named_rows' if literal else 'anchor_rows']
    bound=W*scale+sum(roles[r]*v for r,v in b.items())+sum(other[d]*v for d,v in maxh.items())-(55-g)*low
    bound-=sum(floor[j if literal else t] for j,(m,t) in enumerate(home))
    assert record['total']==bound<11940*scale
    return f'root {i} degree {g} ordinary donor columns {len(w1)} independent ordinary faces {len(standalone)} independent marked alternatives {num} total {bound} scale {scale} strict gap {11940*scale-bound}\n'
def main():
    data,info=parse()
    for case in map(int,sys.argv[1:]):
        W=741;state=scope(data,info,case,W)
        for literal in [False,True]:
            for file in sorted((p/f"{'literal' if literal else 'anchor'}_{case}_{W}_7").glob('*.json')):
                dest=file.with_suffix('.verified')
                if dest.exists():continue
                rec=json.loads(file.read_text())
                if rec.get('open',True):continue
                text=verify(rec,state,literal);dest.write_text(text);print(case,text.strip(),flush=True)
if __name__=='__main__':main()
