"""Independently permute the marked corners, then replay every reciprocal-pair price as integers."""
from collections import defaultdict
from itertools import combinations,permutations
from pathlib import Path
from functools import lru_cache
import json,struct,sys
P=Path(__file__).resolve().parent;B=P/'edge17';F=P.parent/'stars'
@lru_cache(maxsize=None)
def perm(x):return set(permutations(x))
@lru_cache(maxsize=None)
def embeddings(w,markers,i):
    other=tuple(j for j in range(4)if i!=j);desired=tuple(markers[j]for j in other)
    return [dict(zip(other,[x%4 for x in p])) for p in perm(w) if tuple(x//4 for x in p)==desired]

def labels():
    tokens=[tuple(map(int,s.split()))for s in (F/'tokens_17.txt').read_text().splitlines()];stored=defaultdict(set)
    for r,*c in struct.iter_unpack('<I6B',(B/'labeled_pairs.bin').read_bytes()):stored[r].add(tuple(c))
    nr=0;ng=0
    for i,R in enumerate(struct.iter_unpack('<4H',(F/'rows_17.bin').read_bytes())):
        points=[tokens[t]for t in R];ds=[x[0]for x in points];hs=[sum(x//4 for x in p[1:])for p in points];e=sum(x%4 for p in points for x in p[1:])//2;h=sum(hs)//3;g=60+2*h+e-sum(ds)
        if not(13<=g<=18 and ds.count(16)<=1 and h+e<=12):assert i not in stored;continue
        markers=tuple(h-z for z in hs);Tables=[embeddings(p[1:],markers,j)for j,p in enumerate(points)];pairs=list(combinations(range(4),2));states={()}
        assignments=[([],[])];
        for j,table in enumerate(Tables):
            got=[]
            for prev,edges in assignments:
                for p in table:
                    if all(prev[k][j]==p[k]for k in range(j)):
                        got.append((prev+[p],edges+[1+p[k]+h-markers[j]-markers[k] for k in range(j)]))
            assignments=got
        expect=set()
        for prev,_ in assignments:
            c=tuple(1+prev[a][b]+h-markers[a]-markers[b]for a,b in pairs);expect.add(c)
            assert all(ds[a]+ds[b]-cc>=20 for (a,b),cc in zip(pairs,c))
            assert all(sum(ds[j]for j in range(4)if j!=k)-sum(cc for pair,cc in zip(pairs,c)if k not in pair)+1+markers[k]>=31 for k in range(4))
        assert expect and expect==stored[i];ng+=1;nr+=len(expect)
    assert ng==len(stored);print('compatible four-corner rows',ng,'labelled pair tables',nr,'all pair and triple unions >=20 and >=31',flush=True)

def prices():
    from seventeen_pairs import model
    for f in sorted(B.glob('pairs_18_*_n*.json')):
        n,threshold,ct,d,b,y=json.loads(f.read_text());eq,N,p,ix,val,ub,x=model(n,threshold);assert list(x)==ct and min(y[eq:])>=0
        bound=0
        for j,c in enumerate(ub):
            s=sum(int(val[i])*y[int(ix[i])] for i in range(p[j],p[j+1]));bound+=c*max(0,(d if j==len(ub)-1 else 0)-s)
        assert b==bound;print('reciprocal and row pairs',n,ct,'bound',b,d,'strict',b<d,flush=True)
if __name__=='__main__':
    if 'certs' not in sys.argv:labels()
    if 'labels' not in sys.argv:prices()
