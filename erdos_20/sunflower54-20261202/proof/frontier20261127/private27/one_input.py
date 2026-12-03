"""Mark the other row through the triple left by the unique private point."""
from pathlib import Path
from collections import Counter,defaultdict
import json,sys
p=Path(__file__).resolve().parent;q=p.parent/'support';old=q.parents[1]/'frontier20261120_push'/'next'
sys.path.insert(0,str(q));sys.path.insert(0,str(old));from catalogue import physical
from marked_pair import flag

def main():
    T=[tuple(map(int,x.split())) for x in (old/'tokens.txt').open()];idx={v:i for i,v in enumerate(T)};scale,terms,top=json.loads((q/'bound_55_20_17_low7.json').read_text());y=dict(terms)
    tokens=sorted(range(len(T)),key=lambda t:(T[t][0]>7,t));price={t:y[0]+(1 if T[t][0]<=7 else -1)*y.get(j,0) for j,t in enumerate(tokens,1)}
    choices=json.loads((p/'one_private_tokens.json').read_text());want={(x,h,k) for a,b,c,u,v,w,L in choices for x,h,k in [(a,u,v),(b,u,w),(c,v,w)]};records=[]
    for d in sorted({T[t][0] for t,h,k in want}):
        for i,K in enumerate(physical(d)):
            bits=sorted({1<<j for e in K for j in range(e.bit_length()) if e>>j&1});freq={v:sum(bool(v&e) for e in K) for v in bits};base=defaultdict(list);tags={};W=0
            for e in K:
                hits=Counter(e&z for z in K if e!=z);sig=tuple(sorted(4*hits[e^v]+hits[v] for v in bits if v&e));tags[e]=idx[d,*sig]
                W+=3*(d+hits[0])-sum(x//4 for x in sig)
                for v in bits:
                    if v&e:base[e^v].append((e,v))
            loss=max(0,sum(price[t] for t in tags.values())-scale)
            if loss>951393755:continue
            for X,rs in base.items():
                if len(rs)!=2:continue
                a=X&-X;b=X^a
                for (r,u),(s,v) in (rs,rs[::-1]):
                    if freq[u]!=1:continue
                    for first,second in [(a,b),(b,a)]:
                        key=tags[r],freq[first],freq[second]
                        if key not in want:continue
                        roles=[]
                        for w in bits:
                            if w&r:continue
                            edges=[e^w for e in K if e&w];hist=Counter(int(bool(e&first))+2*int(bool(e&second)) for e in edges)
                            assert hist[3]==int(w==v)
                            roles.append((hist[0],hist[1],hist[2],flag(edges,first,second),int(w==v)))
                        records.append([*key,d,i,loss,W,sorted(roles)])
    (p/'single_centers.json').write_text(json.dumps(records,separators=(',',':'))+'\n');
    for special in (0,1):
        allowed={item[3] for record in records for item in record[-1] if item[4]==special};allowed.add(0)
        (p/f'single_flags_{special}.txt').write_text(''.join(f'{v}\n' for v in sorted(allowed)))
        print('special',special,'flags',len(allowed),flush=True)
    print('full oriented presentations',len(records),'token triples',len(choices),flush=True)
if __name__=='__main__':main()
