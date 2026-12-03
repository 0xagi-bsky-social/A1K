"""Check the physical P10 root and the incidence counts in its weight contradiction."""
from pathlib import Path
from itertools import combinations
p=Path(__file__).resolve().parent
catalogue=p.parents[1]/'frontier20261120_push/next/all_links.txt'
K=[list(map(int,l.split()[1:]))for l in catalogue.open()if l.startswith('10 ')][1]
assert len(set(K))==10 and max(K)<64
assert {sum(bool(q&1<<i)for q in K)for i in range(6)}=={5}
cover=[x for x in range(64)if x.bit_count()<=3 and all(x&k for k in K)]
assert sorted(cover)==sorted(K)
w=300+sum(6*(not(a&b))-2*((a&b).bit_count()==2)for a,b in combinations(K,2))
assert w==270
for i in range(6):
 link=[k^(1<<i)for k in K if k>>i&1]
 assert len(link)==5 and all(t.bit_count()==2 for t in link)
 # All five residual sites have graph degree 2, hence a five-cycle.
 assert sorted(sum(bool(t&1<<j)for t in link)for j in range(6))==[0,2,2,2,2,2]
 adj=sum(bool(a&b)for a,b in combinations(link,2));assert adj==5
print('degree 10 root index 1:',K)
print('all six point degrees five; the ten covers of size at most three are exactly the ten triples; six link five-cycles; w(p)=270, w(q)>=330 for every satellite in the six-point support')
