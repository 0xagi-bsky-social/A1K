"""Use the uniform overlap cap, optionally imposing a lower cap at every marked row."""
from wholelinks import *
def run(c,upper,lower,read,single):
    mark,ban,_=json.loads((HERE/f'internal_open_{c}_True.json').read_text())[0]
    fixed=td.TYPES[c]+tuple(mark);p=HERE/f'capnine_{c}_{upper}_{lower}_{single}.json'
    groups=roothulls(c,tuple(mark),tuple(ban))[-1]
    ids=range(len(groups[0][1])) if single else [-1]
    prev=json.loads(p.read_text()) if p.exists() else {};out={};opened=[]
    for i in ids:
        key=str(i)
        if not read and key in prev:
            out[key]=prev[key]
        else:
            tr,eq,caps,need,counts=hull(c,tuple(mark),tuple(ban),((0,i),) if i>=0 else ())
            if tr is None:r=['absent']
            else:
                for row in fixed:
                    idx=[j for j,z in enumerate(tr) if z>=0 and (z&row).bit_count()>=2]
                    used=sum((row&z).bit_count()>=2 for z in fixed)
                    eq.append((tuple((j,1) for j in idx),upper-used))
                    if lower:eq.append((tuple((j,-1) for j in idx),used-lower))
                val,cert,_=opt(tr,eq,caps,prev[key][-1] if read else None)
                r=['open' if val>=need else 'excluded',val,need,cert]
            out[key]=r
            if read:assert r==prev[key]
        if out[key][0]=='open':opened.append(i)
        if not read and i%12==0:p.write_text(json.dumps(out,separators=(',',':'))+'\n')
    if read:assert out==prev
    else:p.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(c,upper,lower,single,len(out),len(opened),opened[:40],flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]=='check',int(sys.argv[5]))
