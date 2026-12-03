"""Peak-incidence deficits and a full degree/port replay for the last five-peak, codegree-two cases."""
from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
import struct,sys
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'fourteen'))
from moment import profiles
data=p.parents[1]/'frontier20261120_push/next/all_links.txt'
maxw={9:359,10:442,11:533,12:636,13:741,14:858}
def prepare():
    roots=defaultdict(list)
    for ln in data.open():
        d,*K=map(int,ln.split())
        if d not in maxw or max(K).bit_length()>16:continue
        w=3*d*d+sum(3*int(not(a&b))-int((a&b).bit_count()==2)for a in K for b in K)
        if d==14 or w>=maxw[d]-2:roots[d].append((K,w))
    opts=[]
    for K,w in roots[14]:
        g=[sum(r>>x&1 for r in K)for x in range(16)]
        for s in combinations([x for x,d in enumerate(g)if d<=2],4):
            m=sum(1<<x for x in s);holes=sum(2-g[x]for x in s)
            z=Counter(1+(r&m).bit_count()for r in K)
            if holes+z[3]+3*z[4]>5:continue
            cost=6*holes+4*z[3]+9*z[4];opts.append((K,w,m,cost))
    return roots,opts
def knap(opts,n):
    cost={c:max(w for cost,w in opts if cost==c) for c in {c for c,w in opts}}
    Q=[0]*61
    for _ in range(n):
        Q=[max((Q[b-c]+w for c,w in cost.items()if c<=b),default=-10**6) for b in range(61)]
    return Q
def port(d,tags,cols):
    return (d,*sorted(2*t+c for t,c in zip(tags,cols)))
def members(d,K):
    out=[]
    for A in K:
        ix=[j for j in range(16) if A>>j&1]
        tags=[sum(int((A&R)==1<<x)+4*int((A&R)==(A^(1<<x)))for R in K if R!=A)for x in ix]
        out.append((ix,tags))
    return out
def rowbank(q):
    rows=set()
    for cells in struct.iter_unpack('16B',(p/'cells17.bin').read_bytes()):
        if cells[0]!=18:continue
        d=[sum(cells[m]for m in range(16)if m>>x&1)for x in range(4)]
        if any(n>q[g-9]for g,n in Counter(d).items()):continue
        if any(sum(cells[m]for m in range(16)if (m>>i&1)and(m>>j&1))>2 for i in range(4)for j in range(i)if d[i]==d[j]==14):continue
        tok=[]
        for i,v in enumerate(d):
            other=[j for j in range(4)if j!=i]
            tok.append(port(v,[cells[(1<<i)|(1<<j)]+4*cells[15^(1<<j)]for j in other],[d[j]==14 for j in other]))
        rows.add(tuple(sorted(tok)))
    return rows
def solve(q,roots,opts,reach,other):
    rows=rowbank(q);tokens=set(t for r in rows for t in r);stars=set()
    for d,cnt in enumerate(q,9):
        if not cnt:continue
        for K,w in roots[d]:
            if d<14 and other+reach[5][60]+w-maxw[d]<12540:continue
            if d==14:
                candidates=[(m,c)for K1,w1,m,c in opts if K1==K and w+reach[4][60-c]+other>=12540]
            else:
                candidates=((sum(1<<i for i in s),0)for s in combinations(range(16),5))
            features=members(d,K)
            for m,c in candidates:
                words=[]
                for ix,tags in features:
                    t=port(d,tags,[m>>i&1 for i in ix])
                    if t not in tokens:break
                    words.append(t)
                else:stars.add((d,w,c,tuple(sorted(words))))
    print('initial',q,'colored stars',len(stars),'rows',len(rows),'by degree',sorted(Counter(s[0]for s in stars).items()),flush=True)
    while rows and stars:
        size=len(rows)+len(stars)
        cap={d:max((w for g,w,c,t in stars if g==d),default=-10**6)for d in range(9,14)}
        ordinary=sum(q[d-9]*v for d,v in cap.items())
        peak={(c,w)for g,w,c,t in stars if g==14}
        K4=knap(peak,4);K5=knap(peak,5)[60]
        if any(q[d-9]and cap[d]<0 for d in cap):print('missing required grades',q,[d for d in cap if q[d-9]and cap[d]<0],flush=True);return
        if ordinary+K5<12540:print('weight contradiction',q,ordinary,K5,'total',ordinary+K5,flush=True);return
        stars={s for s in stars if (ordinary+K4[60-s[2]]+s[1] if s[0]==14 else ordinary+K5-cap[s[0]]+s[1])>=12540}
        offer={t for _,_,_,ts in stars for t in ts}
        rows={r for r in rows if set(r)<=offer}
        offered={t for r in rows for t in r}
        stars={s for s in stars if set(s[3])<=offered}
        print('iteration',len(stars),len(rows),flush=True)
        if len(rows)+len(stars)==size:break
    if not rows or not stars:print('empty',q,flush=True);return
    import json
    ts=sorted({t for r in rows for t in r});idx={t:i for i,t in enumerate(ts)}
    out={'profile':q,'tokens':ts,'stars':[[d,w,c,[idx[t]for t in ss]]for d,w,c,ss in sorted(stars)],'rows':[[idx[t]for t in r]for r in sorted(rows)]}
    (p/('five_two_'+'-'.join(map(str,q))+'.json')).write_text(json.dumps(out,separators=(',',':')))
    print('fixed point',q,len(stars),len(rows),flush=True)
def main():
    roots,opts=prepare();costs={(c,w)for K,w,m,c in opts};reach={i:knap(costs,i)for i in (4,5)}
    print('physical marked peak options',len(opts),'maximum weight for five peaks',reach[5][60],flush=True)
    for q in profiles(17):
        if q[-1]!=5:continue
        other=sum(q[d-9]*maxw[d] for d in range(9,14))
        ceiling=other+reach[5][60]
        print('degree inventory',q,'maximum weight',ceiling,flush=True)
        if ceiling>=12540:
            assert ceiling<=12542
            solve(q,roots,opts,reach,other)
if __name__=='__main__':main()
