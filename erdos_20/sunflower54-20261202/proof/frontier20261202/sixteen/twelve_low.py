"""The twelve low neighbors of roots 19 or 33 leave only three degree units of slack."""
from itertools import combinations_with_replacement
from pathlib import Path
from coverage import here
from collections import Counter
def histograms():
    profiles=set()
    for deficits in combinations_with_replacement(range(17),3):
        ds=[11]*12+[15]*5
        for j in deficits:ds[j]-=1
        profiles.add(tuple(sorted(ds)))
    return sorted(profiles)
if __name__=='__main__':
    with (here/'twelve_low_histograms.txt').open('w') as f:
        for i,P in enumerate(histograms()):print(i,*P,file=f)
    print(len(histograms()),'histograms')
