"""Trace margins on a possible row with two high and two low sites at size 56."""
from itertools import combinations,product
from collections import Counter
import json
from pathlib import Path
from restricted_cells import permitted
here=Path(__file__).resolve().parent
sites=range(4);pairs=list(combinations(sites,2));triples=list(combinations(sites,3));hist=Counter();themes=Counter();profiles=[];stage=Counter();stage_profiles=Counter()
for t in product(range(2),repeat=4):
    if any(v and 0 in s and 1 in s for s,v in zip(triples,t)):continue
    for p in product(range(4),repeat=6):
        if p[0] or sum(p)+2*sum(t)>7:continue
        u=[d-1-sum(v for s,v in zip(triples,t) if i in s)-sum(v for s,v in zip(pairs,p) if i in s) for i,d in enumerate((9,9,14,14))]
        if min(u)<0 or max(u)>10:continue
        g=55-sum(u)-sum(t)-sum(p);assert 0<=g<=20
        so=sorted(u,reverse=True)
        if sum(so[:3])+2*g>62:continue
        if any(u[i]==10 and sum(v for s,v in zip(pairs,p) if i in s)>6 for i in sites):continue
        # Pair of low points has codegree one. All three high pairs together
        # occur at most three times, hence a given pair has at most three occurrences.
        high_pair=1+sum(v for s,v in zip(triples,t) if 2 in s and 3 in s)+p[-1]
        if high_pair>3:continue
        stage['H62']+=1;stage_profiles[g,tuple(so)]+=1
        if so[1]>=9:continue
        stage['after9+9']+=1;assert (g,tuple(so))==(19,(10,8,6,6))
        if not permitted(*so[:3],g):continue
        hist[g]+=1;themes[g,tuple(so)]+=1;profiles.append([u,p,t,g,high_pair])
assert stage=={'H62':22,'after9+9':4} and not profiles
out={'stages':stage,'H62_profiles':[[a,b,c] for (a,b),c in sorted(stage_profiles.items())],'margin_counts_by_g':dict(sorted(hist.items())),'total':len(profiles),'top':[[a,b,c] for (a,b),c in sorted(themes.items())],'profiles':profiles}
(here/'h62/paired_high_row56.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print(hist,len(profiles),len(themes))
