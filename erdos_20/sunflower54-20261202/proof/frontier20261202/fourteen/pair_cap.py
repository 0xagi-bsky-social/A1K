"""Check all marked ends of a pair realizing the greatest peak codegree at a specified value."""
from pathlib import Path
import os,re,sys,subprocess
from search import here,prev,raw
from collections import Counter
def check(v,c):
    board=prev/f'board{v}_general';exe=here/('cohigh' if v==18 else 'cohigh17')
    primary=here/('cohigh18' if v==18 else 'cohigh17_results')
    roots=[list(map(int,l.split()[1:])) for l in (board/'pairwide_links.txt').open() if l.startswith('14 ')]
    assert len(roots)==200
    dest=here/f'cap_marked{v}';dest.mkdir(exist_ok=True);cover=Counter()
    for i,K in enumerate(roots):
        if max(K).bit_length()>=v:continue
        marks=[j for j in range(max(K).bit_length()) if sum(bool(e&(1<<j)) for e in K)==c]
        if not marks:continue
        general=r'result 55 14 %d -1 threshold 1 alignments \d+ pruned \d+ leaves \d+ colored \d+ open 0 peak pool \d+'%i
        if any(lines and re.fullmatch(general,lines[-1]) for f in primary.glob(f'{i}_*.out') if (lines:=f.read_text().splitlines())):
            cover['full-root']+=len(marks);continue
        for j in marks:
            out=dest/f'{i}_{j}.out';pattern=general.replace('-1 threshold',f'{j} threshold')
            if not out.exists() or not re.fullmatch(pattern,out.read_text().strip()):
                with out.open('w') as f:subprocess.run([exe,'55','14',str(i),str(j)],cwd=board,stdout=f,check=True,env=dict(os.environ,SUN18_MINIMUM_LOWER='9',SUN18_MINIMUM_UPPER='12'))
            assert re.fullmatch(pattern,out.read_text().strip()),out
            cover['marked']+=1
        print('finished root',v,c,i,flush=True)
    print('complete',v,c,'marks',sum(cover.values()),'via',dict(cover),flush=True)
if __name__=='__main__':
    for c in map(int,sys.argv[1:]):
        for v in (18,17):check(v,c)
