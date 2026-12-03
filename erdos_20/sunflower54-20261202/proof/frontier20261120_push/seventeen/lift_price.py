"""Lift a price through deletion of unsupported corner incidences in reverse order."""
import json,sys,struct
from pathlib import Path
from collections import Counter
P=Path(__file__).resolve().parent
S=P.parent/'stars';sys.path.insert(0,str(S))
from peak_witness import getu

def run(board,peak,check=False,cap=0):
    original=f'dis18_n{board}_{peak}' if cap==18 else f'no20peak{board}_{cap}_{peak}' if cap else 'minpeak%d_%d'%(board,peak);src=json.loads((S/f'join_{original}.json').read_text())
    t=[tuple(map(int,l.split())) for l in (S/f'tokens_{board}.txt').read_text().splitlines()]
    links=[list(map(int,l.split())) for l in (S/f'stars_{board}.txt').read_text().splitlines()]
    links=[l for l in links if l[0]<=src.get('cap_degree',16) and (l[0]!=16 or l[2]) and (l[0]<15 or min(sum(a//4+a%4 for a in t[i][1:]) for i in l[3:])<=l[0]-9)]
    rs=[]
    rows_file=P/'rows_max18.bin' if cap==18 else S/f'rows_{board}.bin'
    for r in struct.iter_unpack('<HHHH',rows_file.read_bytes()):
        ds=[t[i][0] for i in r];h=sum(a//4 for i in r for a in t[i][1:])//3;e=sum(a%4 for i in r for a in t[i][1:])//2
        dis=60+2*h+e-sum(ds)
        if max(ds)<=src.get('cap_degree',16) and dis<=src.get('max_dis',20) and ds.count(16)<=1 and 1+h+e<=peak:rs.append((r,dis,h))
    history=[];stars=links;rows=rs
    while True:
        rt={i for r,_,_ in rows for i in r}
        gone=[s for s in stars if any(i not in rt for i in s[3:])]
        stars=[s for s in stars if all(i in rt for i in s[3:])]
        st={i for s in stars for i in s[3:]}
        missing=[r for r in rows if any(i not in st for i in r[0])]
        rows=[r for r in rows if all(i in st for i in r[0])]
        history.append((gone,missing,rt,st))
        if not missing:break
    assert (len(stars),len(rows))==(src['stars'],src['rows'])
    y=src['dual'][:len(t)];a,b,c=src['dual'][-3:];assert min(a,b,c)>=0
    def sv(s):return s[2]*a+sum(y[i] for i in s[3:])
    def rv(row):
        r,d,h=row
        return -sum(y[i] for i in r)-b*d-c*h
    by={d:min((sv(s) for s in stars if s[0]==d),default=10**15) for d in range(6,17)}
    rm=min(map(rv,rows));adjust=[]
    for gone,missing,rt,st in reversed(history):
        def share(amount,n):return max(0,(amount+n-1)//n)
        delta=max((share(rm-rv(row),sum(i not in st for i in row[0])) for row in missing),default=0)
        for i in {i for r,_,_ in missing for i in r if i not in st}:y[i]-=delta
        delta2=max((share(by[s[0]]-sv(s),sum(i not in rt for i in s[3:])) for s in gone),default=0)
        for i in {i for s in gone for i in s[3:] if i not in rt}:y[i]+=delta2
        adjust.append([len(gone),len(missing),delta,delta2])
    assert all(sv(s)>=by[s[0]] for s in links) and min(map(rv,rs))>=rm
    name=(f'lifted_no20_{board}_{cap}_{peak}' if cap else 'lifted%d_%d'%(board,peak))
    record=dict(v=board,dual=y+[0,0,a,b,c],floor=src['floor'],base=original,adjust=adjust)
    path=S/f'join_{name}.json';output=P/('all_pointed_tokens.json' if board==17 else f'all_pointed_{board}_tokens.json')
    if cap==18:
        record.update(cap_degree=16,max_dis=18,rows_file='../seventeen/rows_max18.bin')
        output=P/'partner18_pointed.json'
    elif cap:
        record.update(cap_degree=cap,max_dis=19)
        output=P/f'no20_pointed_{board}_{cap}.json'
    if check:assert record==json.loads(path.read_text())
    else:path.write_text(json.dumps(record,separators=(',',':'))+'\n')
    chosen=sorted(getu(board,name,pointed=True));assert all(1+sum(a//4 for z in r for a in z[1:])//3+sum(a%4 for z in r for a in z[1:])//2>peak for r in chosen)
    data=json.dumps(chosen,separators=(',',':'))+'\n'
    if check:assert data==output.read_text()
    else:output.write_text(data)
    print('restoration steps',adjust,'remaining mandatory signatures',len(chosen),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]=='check',int(sys.argv[4]) if len(sys.argv)>4 else 0)
