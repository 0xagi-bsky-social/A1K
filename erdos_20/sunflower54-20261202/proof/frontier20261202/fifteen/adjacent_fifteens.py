"""Traverse all matching pairs of degree-fifteen links at a prescribed minimum codegree."""
import os,sys,subprocess
from pathlib import Path
from collections import defaultdict
from itertools import combinations_with_replacement
import seven_high_pairs as graphops
here=Path(__file__).resolve().parent
q=here.parents[1]/'frontier20261127'
def build(v):
    s=(here/f'six_high_pairs{v}.cpp').read_text()
    old='"'+str(here/'six_pair_roles.txt')+'"'
    assert s.count(old)==1;s=s.replace(old,'getenv("SUNFLOWER_HIGH_PAIRS")')
    # Known minimum degree eight on both boards once the seven cover has been replayed.
    s=s.replace('minimumLower()==6&&minimumUpper()==12','minimumLower()==8&&minimumUpper()==12')
    src=here/f'all_high_pairs{v}.cpp';exe=here/f'all_high_pairs{v}';src.write_text(s)
    flags=(here/f'degreecover55_{v}.flags').read_text().split()
    flags=[f for f in flags if f not in ('DONOR_SELECTION','SEGMENT_JOURNAL')]
    subprocess.run(['g++','-std=c++20','-O2','-march=native',*['-I'+str(z)for z in (q/'board18_general',q/'single16',q/'single16/reciprocal18',q.parent/'frontier20261120_push/next')],*['-D'+f for f in flags],str(src),'-o',str(exe)],check=True)
def prepare(co):
    bins=defaultdict(list)
    for t,K in enumerate(graphops.shapes[15]):
        for u in range(max(K).bit_length()):
            g=graphops.graph(K,u)
            if len(g)==co:bins[graphops.canonical(g,())].append((t,u))
    data={(a,x,b,y)for L in bins.values()for ((a,x),(b,y))in combinations_with_replacement(sorted(L),2)}
    table=here/f'paired_fifteens_co{co}.txt'
    table.write_text(''.join(' '.join(map(str,r))+'\n'for r in sorted(data)))
    return table
def run(v,co,roots):
    tab=prepare(co);allroots={int(l.split()[0])for l in tab.read_text().splitlines()};exe=here/f'all_high_pairs{v}'
    for i in (roots if roots else sorted(allroots)):
        if i not in allroots:continue
        file=here/f'allpair_{v}_{co}_{i}.out'
        if file.exists() and 'result 55 15 ' in file.read_text():continue
        with file.open('w') as out:subprocess.run([exe,'55','15',str(i),'-1'],stdout=out,cwd=q/f'board{v}_general',env=dict(os.environ,SUN18_MINIMUM_LOWER='8',SUN18_MINIMUM_UPPER='12',SUNFLOWER_HIGH_PAIRS=str(tab)),check=True)
        print('board',v,'codegree',co,file.read_text().strip(),flush=True)
if __name__=='__main__':
    v=int(sys.argv[1])
    if sys.argv[2]=='build':build(v)
    else:run(v,int(sys.argv[2]),list(map(int,sys.argv[3:])))
