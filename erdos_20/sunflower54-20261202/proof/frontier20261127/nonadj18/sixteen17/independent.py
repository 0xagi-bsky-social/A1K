"""Ordinary replay for a fixed complete (possibly connected) degree-sixteen triple link."""
from pathlib import Path
from functools import cache
from itertools import combinations,permutations
from collections import Counter
from math import comb
import sys,json,time
from domains import H,BASE,autos,physical,components
from anchors import import_seventeen
sys.path.insert(0,str(BASE/'adjacent'))
from replay import allowed,by_n,verify_prices,maskbits,faces,fileints
from supports import shape
MOBILE_ROLES=BASE/'adjacent17'/'target_roles.txt'
MOBILE_DEGREE=17
def bit(seq):return sum(1<<i for i in seq)
def points(seq):return sorted(set(v for e in seq for v in maskbits(e)))
def shift(edge,mapping):return bit(mapping[i] for i in maskbits(edge))
def group_check(group,rows):
    actual=set(rows);n=len(points(rows));ident=tuple(range(n))
    assert ident in group
    for g in group:
        assert sorted(g)==list(range(n)) and {shift(e,g) for e in rows}==actual
def generic_weights(path,n,groups,segments,shared,left_size,right_size):
    # The groups supplied by the generator need only consist of valid symmetries.
    # Equality to the full labeled multinomial domain proves that no placement was lost.
    def lookup(group):
        @cache
        def rep(word):
            images={tuple(word[i] for i in g) for g in group}
            return min(images),len(images)
        return rep
    caches=tuple(lookup(g) for g in groups);counts=Counter();seen=set();charts=[]
    for l in path.read_text().splitlines():
        v,*board=map(int,l.split());left=board[:shared+left_size];right=board[shared+left_size:]
        assert left[:shared]==list(range(shared)) and len(right)==right_size and len(set(board))==len(board) and set(range(n))|set(board)==set(range(v))
        word=tuple(int(i in left)+2*int(i in right) for i in range(shared,n))
        keys=[];weight=1
        for s,rep in zip(segments,caches):
            c,orbit=rep(tuple(word[i] for i in s));keys.append(c);weight*=orbit
        key=tuple(keys)
        assert key not in seen
        counts[word.count(1),word.count(2)]+=weight;seen.add(key)
        charts.append((v,left,right))
    m=n-shared
    assert counts=={(a,b):comb(m,a)*comb(m-a,b) for a in range(left_size+1) for b in range(right_size+1) if a+b<=m}
    return charts
@cache
def near_shapes(mobile,marked,shared):
    f=shape[mobile];n=1+max(max(t) for t in f);other=[i for i in range(n) if i!=marked]
    g=tuple(sum(1<<i for i in t if i!=marked) for t in f if marked in t)
    if len(g)!=len(shared):return ()
    triples=tuple(bit(t) for t in f if marked not in t)
    order={bit(t):i for i,t in enumerate(combinations(range(n-1),3))}
    answer=set()
    for pi in permutations(range(n-1)):
        mp=dict(zip(other,pi))
        if sorted(shift(e,mp) for e in g)==list(shared):answer.add(sum(1<<order[shift(e,mp)] for e in triples))
    return tuple(sorted(answer))
@cache
def size_groups(n):
    T,_,_=by_n(n)
    return tuple(sum(1<<i for i,t in enumerate(T) if t.bit_count()==k) for k in range(5))
def inspect_case(first,shared,near,far,charts,raw,receipts):
    data=[s.split() for s in raw.read_text().splitlines()]
    assert data[-1][0]=='summary'
    open_expected={tuple(map(int,s[1:4])):int(s[4]) for s in data[:-1]}
    assert len(open_expected)==int(data[-1][-1])
    d={};simple={};enhanced={}
    if open_expected:
        folder=raw.parent
        while True:
            if receipts.exists() and len(receipts.read_text().splitlines())==len(open_expected):
                d={tuple(x['case']):x for line in receipts.read_text().splitlines() for x in (json.loads(line),)}
                break
            sf=folder/'sieve.txt';hf=folder/'hard.txt';hp=folder/'hard_prices.jsonl'
            strong=folder/'strong_prices.jsonl'
            if hf.exists() and strong.exists() and len(strong.read_text().splitlines())==len(hf.read_text().splitlines()):hp=strong
            sf2=folder/'strong_sieve.txt';hf2=folder/'strong_hard.txt';hp2=folder/'last_prices.jsonl'
            if sf.exists() and hf.exists() and sf2.exists() and hf2.exists():
                a=sf.read_text().splitlines();b=hf.read_text().splitlines()
                a2=sf2.read_text().splitlines();b2=hf2.read_text().splitlines()
                if len(a)+len(b)==len(open_expected) and len(a2)+len(b2)==len(b) and (not b2 or (hp2.exists() and len(hp2.read_text().splitlines())==len(b2))):
                    simple={tuple(map(int,q[:3])):tuple(map(int,q[3:])) for line in a for q in (line.split(),)}
                    enhanced={tuple(map(int,q[:3])):tuple(map(int,q[3:])) for line in a2 for q in (line.split(),)}
                    if b2:d={tuple(x['case']):x for line in hp2.read_text().splitlines() for x in (json.loads(line),)}
                    assert set(enhanced)|set(d)=={tuple(map(int,line.split()[:3])) for line in b}
                    break
            if sf.exists() and hf.exists():
                a=sf.read_text().splitlines();b=hf.read_text().splitlines()
                if len(a)+len(b)==len(open_expected) and (not b or (hp.exists() and len(hp.read_text().splitlines())==len(b))):
                    simple={tuple(map(int,q[:3])):tuple(map(int,q[3:])) for line in a for q in (line.split(),)}
                    if b:
                        d={tuple(x['case']):x for line in hp.read_text().splitlines() for x in (json.loads(line),)}
                        assert {tuple(map(int,line.split()[:3])) for line in b}==set(d)
                    break
            time.sleep(2)
    assert len(d)+len(simple)+len(enhanced)==len(open_expected) and set(d)|set(simple)|set(enhanced)==set(open_expected)
    checked=cnt=remaining=0;peak=0;ac=16+MOBILE_DEGREE-len(shared);goal=55-ac
    for bid,(n,a,b) in enumerate(charts):
        T0,whole,_=by_n(n);k0,k1,k2,k3,k4=size_groups(n)
        def valid(oo):
            x=whole
            for f in oo:x&=allowed(n,first,f)
            return x
        nearrows=[faces(x,a) for x in near];farrows=[faces(x,b) for x in far]
        nvalid=[valid(ff) for ff in nearrows];fvalid=[valid(ff) for ff in farrows]
        cnt+=len(nearrows)*len(farrows)
        for j,ff in enumerate(nearrows):
            for l,gg in enumerate(farrows):
                mask=nvalid[j]&fvalid[l];assert not mask&1
                exact=(mask&k4).bit_count()
                if exact+20*(mask&k1).bit_count()+6*(mask&k2).bit_count()+2*(mask&k3).bit_count()<goal:continue
                forced=first+shared+ff+gg;assert len(forced)==ac
                def cap(t,d):
                    return 1 if t.bit_count()==4 else max(0,{1:d,2:6,3:2}[t.bit_count()]-sum(u&t==t for u in forced))
                upper=ac+exact+sum(cap(T0[v],20) for v in maskbits(mask&~k4));peak=max(peak,upper)
                key=bid,j,l
                if upper<55:continue
                assert open_expected[key]==upper;checked+=1
                T=sorted(t for v in maskbits(mask) for t in (T0[v],) if cap(t,18)>0);u=[cap(t,18) for t in T]
                rows=[e|1<<25 for e in first]+[e|3<<25 for e in shared]+[e|1<<26 for e in ff+gg]
                if key in simple or key in enhanced:
                    deg=16 if key in enhanced else 18
                    if deg==16:
                        T=sorted(t for v in maskbits(mask) for t in (T0[v],) if cap(t,16)>0);u=[cap(t,16) for t in T]
                    claimed,*prices=(enhanced[key] if deg==16 else simple[key]);covered=set();cost=0
                    for tag in prices:
                        if tag<0:
                            seed,rev=divmod(-tag-1,2);members=rows+T;dforce=len(rows)
                            assert 0<=seed<len(members) and deg==16
                            clique=[seed];order=range(len(members)-1,-1,-1) if rev else range(len(members))
                            def meet(i,j):
                                return members[i]&members[j] or (i>=dforce and j>=dforce and any(not(r&members[i]) and not(r&members[j]) for r in rows))
                            for z in order:
                                if z!=seed and all(meet(z,i) for i in clique):clique.append(z)
                            covered.update(j-dforce for j in clique if j>=dforce);cost+=20-sum(j<dforce for j in clique)
                        elif tag>=1000000000:
                            e=tag-1000000000;assert deg==16 and e.bit_count() in (2,3)
                            covered.update(i for i,z in enumerate(T) if z&e==e);cost+={2:6,3:2}[e.bit_count()]-sum(r&e==e for r in rows)
                        elif tag<len(rows):
                            e=rows[tag];covered.update(i for i,z in enumerate(T) if not(e&z));cost+=20-sum(not(e&z) for z in rows)
                        else:
                            assert tag<len(rows)+n
                            e=1<<(tag-len(rows));covered.update(i for i,z in enumerate(T) if e&z);cost+=deg-sum(bool(e&z) for z in rows)
                    cost+=sum(x for i,x in enumerate(u) if i not in covered)
                    assert cost==claimed<goal
                elif 'prices' in d[key]:
                    deg=d[key].get('degree',18)
                    if deg==16:
                        T=sorted(t for v in maskbits(mask) for t in (T0[v],) if cap(t,16)>0);u=[cap(t,16) for t in T]
                    assert deg in (16,18)
                    verify_prices(rows,T,u,d[key],goal,degree=deg,disjoint_witness=deg==16)
                else:remaining+=1
    assert len(open_expected)==checked
    if open_expected:assert peak==int(data[-1][-3])
    return Counter(roles=1,boards=len(charts),layouts=cnt,certificates=checked-remaining,remaining=remaining)
def anchored(i):
    D=H/f'point_{i}';ff=tuple(sorted(physical(16)[i]));sites=points(ff);group=autos(ff);group_check(group,ff)
    movable=[row.split() for row in MOBILE_ROLES.read_text().splitlines()]
    tests={s.split()[0]:s.split()[1:] for s in (D/'tasks.txt').read_text().splitlines()};visited=set();total=Counter();boards={}
    reps=sorted({min(g[v] for g in group) for v in sites})
    assert set().union(*({g[v] for g in group} for v in reps))==set(sites)
    for root in reps:
        graph=tuple(e^(1<<root) for e in ff if e>>root&1);w=points(graph);free=sorted(set(sites)-set(w)-{root})
        mp={v:j for j,v in enumerate(w+free)};common=tuple(sorted(shift(e,mp) for e in graph));first=tuple(sorted(shift(e,mp) for e in ff if not e>>root&1))
        gg=tuple(set(tuple(free.index(g[x]) for x in free) for g in group if g[root]==root and all(g[x]==x for x in w)))
        for ri,_,near,v,far,k in movable:
            options=near_shapes(near,int(v),common);label=f'{root}_{ri}'
            if not options:assert label not in tests;continue
            assert label in tests;visited.add(label)
            d=D/label;na=1+max(max(e) for e in shape[near])-1;nb=1+max(max(e) for e in shape[far])
            assert tests[label]==[far,str(na),str(nb)] and fileints(d/'near')==options
            assert tuple(sorted(fileints(d/'shared')))==common and tuple(sorted(fileints(d/'fixed')))==first
            bkey=root,na,nb
            if bkey not in boards:
                boards[bkey]=generic_weights(d/'boards',len(w)+len(free),[gg],[range(len(free))],len(w),na-len(w),nb)
            assert (d/'boards').resolve().name==f'chart_{root}_{na-len(w)}_{nb}.txt'
            st=inspect_case(first,common,options,fileints(BASE/f'orient_{far}.txt'),boards[bkey],d/'results.log',d/'fast.jsonl')
            total.update(st)
    assert set(tests)==visited
    print('fixed sixteen',i,'adjacent',dict(total),flush=True)
if __name__=='__main__':
    import_seventeen()
    for k in map(int,sys.argv[1:]):anchored(k)
