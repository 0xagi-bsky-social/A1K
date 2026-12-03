"""Verify the support bound with an integer scalar product on each regenerated column."""
from pathlib import Path
import json,sys
O=Path(__file__).resolve().parent

def check(s):
    if s=='basic':
        from degree_support import model
        k=1;name='support_price'
    elif s=='root':
        from root_support import model
        k=12;name='root_support_price'
    elif s=='marked':
        from marked_support import model
        k=1;name='marked_support_price'
    elif s.startswith('cap'):
        from marked_cap import model as capmodel
        c=int(s[3:]);model=lambda:capmodel(c);k=1;name=f'marked_{c}_price'
    else:raise ValueError(s)
    L,C,U,J,b,eq=model();num,den,places=json.loads((O/(name+'.json')).read_text());y=dict(places);assert den%k==0 and all(v>=0 for j,v in places if j>=eq)
    d=den//k;total=sum(int(rhs)*y.get(i,0)*k for i,rhs in enumerate(b));slack=0
    for col,ub,obj in zip(C,U,J):
        m=0
        for j,z in col:
            z0=round(k*z);assert abs(k*z-z0)<1e-10;m+=z0*y.get(j,0)
        residual=ub*max(0,den*obj-m);slack+=residual
    assert total+slack==num
    print(s,'matrix dimensions',len(L),len(C),'right side',total,'all column residuals',slack,'numerator',num,'denominator',den,'integer support',num//den,flush=True)
if __name__=='__main__':
    for s in sys.argv[1:]:check(s)
