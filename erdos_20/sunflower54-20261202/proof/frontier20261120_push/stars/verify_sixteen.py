"""Reconstruct the mandatory roots and verify one sufficient ordinary certificate per root."""
from peak_residual import H,CDLL,c_int8,c_int32,POINTER,TemporaryDirectory,Path,run,json,sys,Counter
from peak_residual import reconstruct,check_price,realize,banned,physical,rec,extend,orbit_key
from peak_inventory import readlines
from last16 import investigate
from dense_complete import bound_rows,opt
from many_second import partition
from peak_hulls import model
from collections import defaultdict

def price_leaf(data,f,ds,kind,lib):
    if kind=='dense':return banned(f)
    if kind=='base':
        val,_=bound_rows(ds,f,13,data[-1],ambient=16)
        return val==data[1] and val<57
    if kind in ('price','strong'):
        val=physical(ds,f,16,13,data[-1])
        return val[0]=='price' and val[1:]==data[1:] and val[1]<57
    return kind=='nine' and (banned(f) or physical(ds,f,16,13)[0]=='nine')

def corner_leaf(ds,f,leaf,lib):
    if leaf[0]=='nine':return banned(f)
    return leaf[0]=='cert' and check_price(*reconstruct(lib,ds,f),leaf[1])

def further(D,i,j,lib,rb,pb):
    one=json.loads((H/f'peak_res_{i}_{j}.json').read_text())
    h,e,ds,opts=D[i];col=opts[j];f=realize(h,e,col)
    assert rec(D,i,j,lib,True)=='more'
    for m,(_,r,w) in enumerate(one[3]):
        if w[0]!='open':continue
        a=tuple(r);start=f+a
        sec=H/f'peak_second_{i}_{j}_{m}.json'
        if sec.is_file():
            pt,raw,opened,records=json.loads(sec.read_text())
            if opened==0:
                assert pt!=one[1]
                shapes,complete=extend(h,e,ds,col,pt,start,ambient=16)
                assert complete and raw==len(shapes)
                parts=defaultdict(list)
                for r in shapes:parts[orbit_key(a+r,col)].append(r)
                assert len(parts)==len(records)
                for vals,(num,r,leaf) in zip(parts.values(),records):
                    assert len(vals)==num and list(min(vals))==r and corner_leaf(ds,start+tuple(r),leaf,lib)
                continue
        hull=H/f'peak_hull_{i}_{j}_{m}.json'
        if hull.is_file():
            res=json.loads(hull.read_text())
            if res[0] in ('closed','empty'):
                spec=model(i,j,m,D,rb,pb)
                if spec is None:assert res==['empty']
                else:
                    rows,eq,cap,need=spec
                    val,dual,_=opt(rows,eq,cap,res[-1])
                    assert res==['closed',val,need,dual] and val<need
                continue
        big=json.loads((H/f'peak_large_{i}_{j}.json').read_text())
        assert m==0 and big['corner']!=one[1]
        shapes,complete=extend(h,e,ds,col,big['corner'],start,ambient=16)
        parts=partition(shapes,col,a)
        assert complete and len(shapes)==big['models'] and len(parts)==big['orbits']==len(big['cases'])
        for (count,r),(count2,r2,leaf) in zip(parts,big['cases']):
            assert count==count2 and list(r)==r2 and corner_leaf(ds,start+r,leaf,lib)

def main(lo,hi):
    D=json.loads((H/'overlap_13.json').read_text())
    bat={(i,j):a for i,j,a in readlines(H/'peak_batch_0_12897.jsonl')}
    fast={(i,j):a for i,j,a in readlines(H/'peak_fast_6600_12897.jsonl')}
    phys={(i,j):x for i,v in readlines(H/'pointed13_0_6600.jsonl') for j,x in enumerate(v)}
    tight={(i,j):a for i,j,a in readlines(H/'tight_no20_leaves.jsonl')}
    keys=(H/'site16_all_roots.txt').read_text().splitlines()[1:];assert len(keys)==8427
    tally=Counter()
    planfile=H/'sixteen_routes.json'
    route_list=json.loads(planfile.read_text()) if planfile.exists() else None
    if route_list is not None:assert len(route_list)==len(keys)
    new_routes=[]
    with TemporaryDirectory() as tmp:
        so=Path(tmp)/'peak.so';rb=Path(tmp)/'row';pb=Path(tmp)/'pt'
        run(['c++','-std=c++20','-O3','-shared','-fPIC',H/'peak_matrix.cpp','-o',so],check=True)
        for source,binary in [('root_tables',rb),('point_projection',pb)]:run(['c++','-std=c++20','-O3',H.parent/'boards'/f'{source}.cpp','-o',binary],check=True)
        lib=CDLL(str(so));lib.coefficients.restype=POINTER(c_int8);lib.bounds.restype=lib.ceilings.restype=POINTER(c_int32)
        for off,line in enumerate(keys[lo:hi],lo):
            i,j,*data=map(int,line.split());k=i,j;h,e,ds,cols=D[i];f=realize(h,e,cols[j]);assert list(f)==data[9:] and ds==data[:4]
            route=route_list[off] if route_list is not None else None
            disjoint=60+2*sum(h)+sum(e)-sum(ds)
            assert 13<=disjoint<=20
            if route in (None,'twenty') and disjoint==20:why='twenty'
            elif route in (None,'matrix') and bat.get(k):
                assert check_price(*reconstruct(lib,ds,f),bat[k]);why='matrix'
            elif route in (None,'tight') and tight.get(k):
                assert check_price(*reconstruct(lib,ds,f,True),tight[k]);why='tight'
            elif route in (None,'dense') and banned(f):why='dense'
            else:
                s=H/f'peak19_{i}_{j}.json';first=H/f'peak_res_{i}_{j}.json'
                if route in (None,'tight corner') and s.is_file() and json.loads(s.read_text())[0]=='closed':
                    assert investigate(D,i,j,lib,True)=='closed';why='tight corner'
                elif route in (None,'fast') and k in fast and fast[k][0]!='open':
                    assert price_leaf(fast[k],f,ds,fast[k][0],lib);why='fast'
                elif route in (None,'physical') and k in phys and (phys[k][0]!='price' or phys[k][1]<57):
                    assert price_leaf(phys[k],f,ds,phys[k][0],lib);why='physical'
                else:
                    r=json.loads(first.read_text())
                    if r[0]=='more':further(D,i,j,lib,rb,pb);why='second corner'
                    else:assert rec(D,i,j,lib,True) in ('physical','one','nine');why='first corner'
            assert route is None or why==route
            new_routes.append(why);tally[why]+=1
            if (off+1-lo)%250==0:print('processed',off+1,'from',lo,dict(tally),flush=True)
    assert sum(tally.values())==hi-lo
    if route_list is None and (lo,hi)==(0,len(keys)):planfile.write_text(json.dumps(new_routes,separators=(',',':'))+'\n')
    print('verified interval',lo,hi,'exact',dict(tally),flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
