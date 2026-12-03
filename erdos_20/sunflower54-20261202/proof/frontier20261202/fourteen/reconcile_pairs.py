"""Rebuild the pair executables and reconcile every physical root-mark/second-template segment."""
from collections import defaultdict,Counter
from pathlib import Path
import hashlib,json,re,subprocess
from search import here,src,raw,prev
def sha(f):return hashlib.sha256(f.read_bytes()).digest()
def marked_key(edges,point):
    size=max(edges).bit_length()
    incident=[[(b^(1<<i))for b in edges if b>>i&1]for i in range(size)]
    def canon(colors):
        n=len(set(colors))
        while True:
            words=[(colors[i],tuple(sorted(tuple(sorted(colors[j]for j in range(size)if x>>j&1))for x in incident[i])))for i in range(size)]
            order={s:i for i,s in enumerate(sorted(set(words)))}
            colors=tuple(order[w]for w in words)
            if len(order)==n:break
            n=len(order)
        if n==size:
            return tuple(sorted(sum(1<<colors[j] for j in range(size)if r>>j&1)for r in edges))
        block=min((tuple(i for i in range(size)if colors[i]==c)for c,count in Counter(colors).items()if count>1),key=lambda b:(len(b),colors[b[0]]))
        return min(canon(colors[:i]+(n,)+colors[i+1:])for i in block)
    return canon(tuple(int(i==point)for i in range(size)))
def main():
    board=prev/'board17_general';extra=board/'extended_tables'
    inputs=[here/'anchor17.txt',*(board/k for k in ('pairwide_links.txt','all_two_marks17.txt','roles_two_marks17.txt','reciprocal_14.txt','reciprocal_14_graphs.txt','edge_scores.txt')),*(extra/k for k in ('reciprocal_14_corners.txt','reciprocal_14_weights.txt'))]
    exhaustive=[list(map(int,l.split()))for l in (raw/'all_links.txt').open()if l.startswith('14 ')]
    templates=[list(map(int,l.split()))for l in inputs[1].open()]
    donors={i for i,K in enumerate(templates)if K[0]==14 and max(K[1:]).bit_length()<17}
    assert [templates[i]for i in sorted(donors)]==exhaustive and len(donors)==200
    groups=[]
    for folder,exe,newflags in [('cohigh17_results','cohigh17',[]),('degree19_pair_results','degree19_pair',['MATE_CAP=19'])]:
        flags=(here/'cohigh17.flags').read_text().split()+newflags
        assert not {'TRACK_SHORE_PRICES','LOCAL_SHORE12'}&set(flags)
        rebuilt=here/(exe+'_verify')
        subprocess.run(['g++','-O3','-std=c++20','-march=native','-I'+str(src),'-I'+str(raw),'-I'+str(prev/'single16/reciprocal18'),*['-D'+v for v in flags],here/'cohigh17.cpp','-o',rebuilt],check=True)
        assert sha(rebuilt)==sha(here/exe)
        key=hashlib.sha256(b''.join(sha(x)for x in [here/exe,*inputs])).hexdigest()
        groups.append((folder,key))
    info=[];totals=[0]*5;segments=0
    for i,(_, *K) in enumerate(exhaustive):
        size=max(K).bit_length();orbit={}
        for j in range(size):orbit.setdefault(marked_key(K,j),j)
        expected={(j,d)for j in orbit.values()for d in donors}
        data=None
        for folder,key in groups:
            f=here/folder/f'{i}_{key[:16]}.out'
            if f.exists():
                l=f.read_text().splitlines()
                m=re.fullmatch(rf'result 55 14 {i} -1 threshold 1 alignments (\d+) pruned (\d+) leaves (\d+) colored (\d+) open (0) peak pool (\d+)',l[-1])if l else None
                if m:data=list(map(int,m.groups()));break
        assert data is not None,i
        jj=f.with_suffix('.segments');lines=jj.read_text().splitlines()
        assert lines[0]==f'{key} 55 14 {i} -1'
        actual={}
        for line in lines[1:]:
            m,d,*xs=map(int,line.split());assert len(xs)==6 and min(xs)>=0 and (m,d) not in actual
            actual[m,d]=xs
        assert expected==actual.keys(),(i,len(expected),len(actual))
        assert data==[sum(x[j]for x in actual.values())for j in range(5)]+[max(x[5]for x in actual.values())]
        info.append([i,folder,key,len(actual),data,sha(jj).hex(),sha(f).hex()])
        totals=[a+b for a,b in zip(totals,data)];segments+=len(actual)
        if i%25==24:print('verified through root',i,flush=True)
    print('200 first roots, all 200 second templates; distinct first roles',segments//200,'segments',segments,'sum counters',totals,flush=True)
    (here/'pairs17_receipt.json').write_text(json.dumps(dict(total_roots=200,totals=totals,segments=segments,inputs={str(x):sha(x).hex()for x in inputs},roots=info),separators=(',',':'))+'\n')
if __name__=='__main__':main()
