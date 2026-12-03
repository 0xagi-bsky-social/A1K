"""Seventeen-site case under maximum disjointness degree nineteen, with resumable per-donor records."""
from search import here,src,raw,prev,sequence
from pathlib import Path
import hashlib,os,re,subprocess,sys
def build(case):
    srcname='cohigh17' if case=='pair' else 'isolated17'
    flags=(here/(srcname+'.flags')).read_text().split()+['MATE_CAP=19']
    assert 'TRACK_SHORE_PRICES' not in flags and 'LOCAL_SHORE12' not in flags
    out=here/f'degree19_{case}'
    subprocess.run(['g++','-O3','-std=c++20','-march=native','-I'+str(src),'-I'+str(raw),'-I'+str(prev/'single16/reciprocal18'),*['-D'+f for f in flags],here/(srcname+'.cpp'),'-o',out],check=True)
def run(case,ids):
    exe=here/f'degree19_{case}';board=prev/'board17_general';extra=board/'extended_tables'
    paths=[exe,here/'anchor17.txt',*(board/k for k in ('pairwide_links.txt','all_two_marks17.txt','roles_two_marks17.txt','reciprocal_14.txt','reciprocal_14_graphs.txt','edge_scores.txt')),*(extra/k for k in ('reciprocal_14_corners.txt','reciprocal_14_weights.txt'))]
    if case=='isolated':paths.append(board/'role_score_low.txt')
    key=hashlib.sha256(b''.join(hashlib.sha256(f.read_bytes()).digest() for f in paths)).hexdigest()
    dest=here/f'degree19_{case}_results';dest.mkdir(exist_ok=True)
    previous=[here/'cohigh17_results'] if case=='pair' else [here/'isolated17_results',here/'board17',here/'force17']
    for i in ids:
        term=re.compile(rf'result 55 14 {i} -1 threshold \d+ alignments \d+ pruned \d+ leaves \d+ colored \d+ open 0 peak pool \d+')
        o=dest/f'{i}_{key[:16]}.out';headers=f'{key} 55 14 {i} -1';j=o.with_suffix('.segments')
        if any(term.fullmatch(l[-1]) for file in [o,*(f for p in previous for f in p.glob(f'{i}_*.out'))] if file.exists() and (l:=file.read_text().splitlines())):continue
        if not j.exists():j.write_text(headers+'\n')
        print('begin',case,i,flush=True)
        with o.open('w') as out:subprocess.run([exe,'55','14',str(i),'-1'],cwd=board,env=dict(os.environ,SUNFLOWER_SEGMENT_KEY=headers,SUNFLOWER_SEGMENT_FILE=str(j),SUN18_MINIMUM_LOWER=('10' if case=='isolated' else '9'),SUN18_MINIMUM_UPPER='12'),stdout=out,check=True)
        line=o.read_text().splitlines()[-1];print(line,flush=True);assert term.fullmatch(line)
if __name__=='__main__':
    case=sys.argv[1];assert case in ('isolated','pair')
    if sys.argv[2]=='build':build(case)
    else:
        ids=sequence(17) if sys.argv[2]=='all' else list(map(int,sys.argv[2:]))
        run(case,ids)
