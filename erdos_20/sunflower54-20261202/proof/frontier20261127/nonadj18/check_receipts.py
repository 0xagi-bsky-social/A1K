"""Compare independent integer census outputs and replay the pair-avoidance arithmetic."""
from pathlib import Path
H=Path(__file__).resolve().parent
for target_degree in (18,17):
    completed=layouts=boards=traces=peak=0
    for a in range(4):
        cells=[]
        for b in (range(a,4) if target_degree==18 else range(11)):
            prefix=("result","replay") if target_degree==18 else ("versus17","re17")
            first=(H/f'{prefix[0]}_{a}_{b}.log').read_text().strip().splitlines()[-1].split()
            second=list(map(int,(H/f'{prefix[1]}_{a}_{b}.log').read_text().split()))
            assert first[:2]==['summary','types']
            expected=[int(first[i]) for i in (2,3,5,7,9,11,15)]
            assert expected==second and expected[:2]==[a,b] and int(first[13])==int(first[17])==0
            completed+=1;boards+=second[2];layouts+=second[3];traces+=second[4]
            cells.append(second[6]);peak=max(peak,second[6])
        print('degree',target_degree,'source',a,'outside upper row',cells)
    print('cases',completed,'boards',boards,'layouts',layouts,'traces',traces,'total maximum',18+target_degree+peak)
# Any two points whose removal yields an intersecting remainder.
for n in (55,56):
    passed=0
    for d in range(21):
        for e in range(d+1):
            for k in range(e+1):
                h=n-(d+e-k)
                if h>20:continue                 # global intersecting subfamily bound at order 55+
                if n==56 and d>=19:continue      # no degree 19/20 at size 56
                if d>=19 and e>16:continue      # high-point theorem
                if d>=19 and k==0 and e>14:continue  # noncooccurring external-site theorem
                if d>=19 and k in (1,2):continue  # every site in a 19/20 link has link degree >=3
                if (d,e,k) in ((18,18,0),(18,17,0),(18,18,1)):continue
                passed+=1;print('unexcluded',n,d,e,k,h)
    assert passed==0
    print('two-site deletion obstruction exhausted at size',n)
