"""Orbit index of the necessary marked 7-site information; price its literal relaxation."""
import sys,json
from pathlib import Path
from collections import Counter
import low_first as lo
from first import autos,expand
H=Path(__file__).resolve().parent;source=H/'LOW_PARTNER_JOINT55_ALIGNMENTS.log'
def represent(root,info,G):
    q,S,req,bounds=info
    return min((g[q],tuple(sorted((expand(s,g),v) for s,v in req.items())),tuple(sorted((g[j],l,h) for j,(l,h) in bounds.items()))) for g in G)
def main():
    raw=source.read_text().splitlines()
    assert any(l.startswith('root 10 prior alignments') for l in raw)
    for i in (0,8,2,5,1,3,10,9):
        K=tuple(map(int,(H.parent/f'first_{i}.txt').read_text().split()));G=autos(K)
        n=sum(l.startswith(f'align 55 7 {i} ') for l in raw);sets={}
        for j in range(n):
            info=lo.read_role(i,j,source);key=represent(i,info,G);sets.setdefault(key,[]).append(j)
        index=H/f'low_tableaux_{i}.json';index.write_text(json.dumps([j for j in sets.values()],separators=(',',':'))+'\n')
        print('root',i,'eligible marked alignments',n,'ordinary constraint orbits',len(sets),flush=True)
        if '--prices' in sys.argv:
            for js in sets.values():
                j=js[0];q=lo.read_role(i,j,source)[0];path=H/(f'low_first_{i}_{q}_{j}_linear.json')
                if '--full' in sys.argv:path=H/f'low_first_{i}_{q}_{j}.json'
                if not path.is_file():lo.run(i,j,source)
                rec=json.loads(path.read_text());print('ordinary',i,j,'covered',len(js),'upper numerator',rec['cost'],'required',38*rec['den'],flush=True)
if __name__=='__main__':main()
