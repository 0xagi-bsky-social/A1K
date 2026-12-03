"""Deletion invariants for a degree-seven site in a family of order 56."""
from collections import Counter
from itertools import combinations
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'frontier20261120_push/next/all_links.txt'
six=[];seven=[]
for l in p.open():
    d,*L=map(int,l.split())
    if d==6:six.append(L)
    if d==7:seven.append(L)
def signature(L):
    pair=Counter((a&b).bit_count() for a,b in combinations(L,2))
    degrees=tuple(sorted(sum(x>>j&1 for x in L) for j in range(max(L).bit_length()) if any(x>>j&1 for x in L)))
    row=tuple(sorted(tuple(sorted((a&b).bit_count() for b in L if a!=b)) for a in L))
    return tuple(sorted(pair.items())),degrees,row
S={j:signature(six[j]) for j in (231,249,298)}
for j in S:print('six-link',j,'masks',six[j], 'pair intersection magnitudes',S[j][0], 'degrees',S[j][1])
for allowed in ((231,),(231,249,298)):
    ok=[]
    for i,L in enumerate(seven):
        deck=[signature(L[:k]+L[k+1:]) for k in range(7)]
        if all(s in (S[j] for j in allowed) for s in deck):
            ok.append([i,[next(j for j in allowed if S[j]==s) for s in deck],L])
    print('allowed six-link IDs',allowed,'all seven-link classes',len(seven),'passing necessary decks',ok)
