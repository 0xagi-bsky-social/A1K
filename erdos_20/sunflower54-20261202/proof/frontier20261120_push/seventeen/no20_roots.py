"""Build and price the obligatory physical root list under a maximum disjoint degree of nineteen."""
from full_corner import *
from physical_peak13 import signature
def prepare(cap):
    allowed={tuple(map(tuple,r)) for r in json.loads((P/f'no20_pointed_17_{cap}.json').read_text())}
    out=[]
    for n in (12,13):
        inputs=json.loads((P/f'template_manifest_{n}.json').read_text())
        if n==13:
            data=[list(filter(lambda c:len(c)<=13,json.loads(l)[3])) for l in (S/'overlap_13.partial.jsonl').open()]
        else:
            glued={}
            for p in [P/'glued_17_12_0_6500.jsonl',P/'glued_17_12_6500_19405.jsonl']:
                for i,c in map(json.loads,p.open()):assert i not in glued;glued[i]=c
            data=[glued[j] for j in range(len(inputs))]
        assert len(data)==len(inputs)
        for i,((h,e,ds),cols) in enumerate(zip(inputs,data)):
            if min(ds)<(9 if cap==14 else 7) or max(ds)>cap or signature(h,e,ds) not in allowed:continue
            assert 60+2*sum(h)+sum(e)-sum(ds)<=19
            for j,col in enumerate(cols):out.append([n,i,j,h,e,ds,col])
    return out
def main(cap,mode,lo,hi):
    path=P/f'no20_roots_{cap}.json'
    if not path.exists():path.write_text(json.dumps(prepare(cap),separators=(',',':'))+'\n')
    rows=json.loads(path.read_text());assert hi>lo
    if mode=='coverage':
        assert rows==prepare(cap)
        print('physical roots',len(rows),dict(Counter(r[0] for r in rows)),'templates',len(set((r[0],r[1]) for r in rows)),flush=True);return
    dest=P/f'no20_roots_{cap}_{lo}_{hi}.jsonl'
    prev={i:v for i,v in (map(json.loads,dest.read_text().splitlines()) if dest.exists() else ())}
    tally=Counter()
    with TemporaryDirectory() as tmp:
        mat,cl=compile_libs(Path(tmp))
        for k,(n,i,j,h,e,ds,col) in enumerate(rows[lo:hi],lo):
            if mode=='solve' and k in prev:continue
            f=realize(h,e,col)
            if banned(f):leaf=['dense']
            else:
                A,b,u=reconstruct(mat,ds,f,tight=True,board=17,max_degree=cap)
                if mode=='check':
                    leaf=prev[k]
                    if leaf[0]=='price':assert check_price(A,b,u,leaf[1])
                    else:assert leaf==['open']
                else:
                    c=find_price(A,b,u);leaf=['price',c] if c else ['open']
            if mode=='check':assert leaf==prev[k]
            else:
                with dest.open('a') as z:z.write(json.dumps([k,leaf],separators=(',',':'))+'\n')
            tally[leaf[0]]+=1
            if (k+1-lo)%150==0:print('physical',k+1,'of',len(rows),dict(tally),flush=True)
    print('complete interval',lo,min(hi,len(rows)),'of',len(rows),dict(tally),flush=True)
if __name__=='__main__':main(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),int(sys.argv[4]))
