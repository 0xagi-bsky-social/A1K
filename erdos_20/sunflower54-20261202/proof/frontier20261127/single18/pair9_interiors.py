"""Both six-site sides of a P9+P9 root contain a four-set: the ten mark orbits."""
from nine_nine import H,modules,replay_no20
from itertools import combinations_with_replacement,combinations
import json,sys
def marks(a):
    F=a.F[1:];G=a.autos(F);T={a.bit(s) for s in combinations(range(6),4)};m=[]
    while T:
        v=min(T);g={a.im(v,pi) for pi in G};assert g<=T;T-=g;m.append(v)
    assert len(m)==4
    return [(x,y<<6) for x,y in combinations_with_replacement(m,2)]
def checkrun(js,check,joint):
    a,b=modules(check,True);cases=marks(a);print('two-sided marks',cases,flush=True)
    for i in js:
        mk=cases[i];name=f'p9p9_both_{i}'+('_join' if joint else '');target=H/(name+'.json')
        m,meta=a.initial(18,55,'/tmp/sf_single20_proj',join=joint,interior=mk,secondnine='unique',freeMixed=True)
        print('built',name,m[0],len(m[1]),[len(P) for B,P in m[2]],flush=True)
        cert=json.loads(target.read_text())['cert'] if check else b.discover(m)
        gap=None if cert is None else replay_no20.math_cost(m,cert)
        if check:assert gap==b.exact(m,cert)==json.loads(target.read_text())['gap']
        else:target.write_text(json.dumps(dict(case=i,mark=mk,cert=cert,gap=gap,meta=meta),separators=(',',':'))+'\n')
        print(name,'integer margin',gap,flush=True)
        del m,meta,cert
if __name__=='__main__':checkrun([int(x) for x in sys.argv[1:] if not x.startswith('--')],'--check' in sys.argv,'--join' in sys.argv)
