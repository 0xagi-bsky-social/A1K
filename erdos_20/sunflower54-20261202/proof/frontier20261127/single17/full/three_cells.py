"""Three-cell inequalities in a pair-orbit description of an exterior anchor."""
from collections import Counter
def exterior(r,root,cells,x,mult,put,limit=63,disjoint_weight=2):
    n=4-r.bit_count()
    # For a named omission give each singleton either coefficient one or zero.
    # For an anonymous omission sum the inequalities for all n choices.
    for omit in [1<<i for i in range(r.bit_length()) if r>>i&1]+([0] if n else []):
        factor=1 if omit else n
        def score(s,h):
            if not s and not h:return disjoint_weight*factor
            if s.bit_count()+h!=1:return 0
            if h:return factor if omit else n-1
            return factor*int(s!=omit)
        used=sum(score(r&f,0) for f in root)
        W=Counter()
        for (s,h),row in cells.items():
            coeff=score(s,h)
            if coeff:
                for j,b in row.items():W[j]+=b*coeff
        W[x]-=mult*(limit*factor-used);put(W,0)

def pair8(r,root,cells,x,mult,put):
    # All points of an exterior anchor are secondary to the chosen degree-17 root.
    # Every singleton size is at most eight, and distinct sizes cannot both reach eight.
    k=4-r.bit_count()
    names=[1<<i for i in range(r.bit_length()) if r>>i&1]
    def make(terms,rhs):
        row=Counter()
        for S,h,w in terms:
            for j,v in cells.get((S,h),{}).items():row[j]+=w*v
            if not h:rhs-=w*sum((f&r)==S for f in root)
        row[x]-=rhs*mult;put(row,0)
    for i,A in enumerate(names):
        for C in names[:i]:make([(A,0,1),(C,0,1)],15)
        if k:make([(A,0,k),(0,1,1)],15*k)
    if k>=2:make([(0,1,2)],15*k)
