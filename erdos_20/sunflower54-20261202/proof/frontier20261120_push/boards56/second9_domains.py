"""All locations of an additional P9 component whose support avoids the 19/20 point."""
from q8_domains import H,F,full,damaged
from itertools import combinations

def subsets(g):
    out=set()
    for k in range(7):
        for z in combinations(range(6),k):out.add(min(tuple(sorted(p[i] for i in z)) for p in g))
    return sorted(out,key=lambda z:(len(z),z))
def main():
    rows=[]
    for a in subsets(full):
        for b in subsets(damaged):
            if len(a)+len(b)>6:continue
            sites=[*a,*(6+i for i in b)];n=18-len(sites);rows.append([-1,n,*sites,*range(12,n)])
    # 0 represents the complete six-set; 6 and 9 represent the two marked positions of P9.
    for q in [0,6,9]:
        opposition=damaged if q<6 else full;off=6 if q<6 else 0
        for a in subsets(opposition):
            n=18-len(a);rows.append([q,n,*(off+i for i in a),*range(12,n)])
    (H/'second9-domains.txt').write_text(''.join(' '.join(map(str,r))+'\n' for r in rows));print('marked source count',len(rows))
if __name__=='__main__':main()
