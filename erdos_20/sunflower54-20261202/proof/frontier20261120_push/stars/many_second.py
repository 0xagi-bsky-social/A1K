"""Use actual site permutations to reduce large second-corner orbits."""
from peak_residual import *
from itertools import permutations,product
from functools import cache
def partition(rows,col,a):
    groups=defaultdict(list)
    labels=tuple(col)+(0,)*(12-len(col))
    for z,v in enumerate(labels,4):
        groups[(v,tuple((r>>z)&1 for r in a))].append(z)
    # Fix every row of the first placement individually; this subgroup suffices.
    cells=list(groups.values());maskset=sorted({r for row in rows for r in row});idx={r:j for j,r in enumerate(maskset)}
    maps=[]
    for g in product(*(permutations(s) for s in cells)):
        move=list(range(16))
        for old,now in zip(cells,g):
            for u,v in zip(old,now):move[u]=v
        maps.append(tuple(sum(1<<move[t] for t in range(16) if r>>t&1) for r in maskset))
    left={tuple(r) for r in rows};out=[]
    while left:
        rep=min(left);nums=[idx[v] for v in rep]
        hit=left.intersection(tuple(sorted(g[n] for n in nums)) for g in maps)
        out.append((len(hit),rep));left.difference_update(hit)
    return out
def main(check):
    D=json.loads((H/'overlap_13.json').read_text())
    with TemporaryDirectory() as tmp:
        so=Path(tmp)/'matrix.so';run(['c++','-std=c++20','-O3','-fPIC','-shared',H/'peak_matrix.cpp','-o',so],check=True)
        lib=CDLL(str(so));lib.coefficients.restype=POINTER(c_int8);lib.bounds.restype=lib.ceilings.restype=POINTER(c_int32)
        for i,j in [(12053,0),(12053,1),(12053,2),(12052,0),(12052,1),(12052,2)]:
            h,e,ds,opts=D[i];col=opts[j];f=realize(h,e,col);one=json.loads((H/f'peak_res_{i}_{j}.json').read_text());a=tuple(one[3][0][1])
            path=H/f'peak_large_{i}_{j}.json';old=json.loads(path.read_text()) if path.is_file() else None
            pt=2 if i==12052 else 1
            rows,ok=extend(h,e,ds,col,pt,f+a,ambient=16);assert ok
            orbs=partition(rows,col,a);results=[]
            print('root',i,j,'second full stars',len(rows),'orbits',len(orbs),flush=True)
            for k,(weight,r) in enumerate(orbs):
                if old and not check and k<len(old['cases']):results.append(old['cases'][k]);continue
                fixed=f+a+r
                if banned(fixed):v=['nine']
                else:
                    A,b,caps=reconstruct(lib,ds,fixed)
                    if check:
                        v=old['cases'][k][-1]
                        assert v[0] in ('cert','open')
                        if v[0]=='cert':assert check_price(A,b,caps,v[1])
                    else:
                        c=find_price(A,b,caps);v=['cert',c] if c else ['open']
                results.append([weight,list(r),v])
                if not check and k%20==0:path.write_text(json.dumps(dict(corner=pt,models=len(rows),orbits=len(orbs),cases=results),separators=(',',':'))+'\n')
            rec=dict(corner=pt,models=len(rows),orbits=len(orbs),cases=results)
            if check:assert rec==old
            else:path.write_text(json.dumps(rec,separators=(',',':'))+'\n')
            print('finished',i,j,'open',sum(v[0]=='open' for _,r,v in results),flush=True)
if __name__=='__main__':main(sys.argv[1]=='check')
