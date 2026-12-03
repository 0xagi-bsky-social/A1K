"""Fresh two-star enumerations with separated global and local deficit budgets."""
from pathlib import Path
import argparse,hashlib,os,subprocess,time

here=Path(__file__).resolve().parent;front=here.parents[1];old=front.parent/'frontier20261120_push/next'
parser=argparse.ArgumentParser();parser.add_argument('sites',type=int,choices=[17,18]);parser.add_argument('order',choices=['standard','reverse']);parser.add_argument('action',choices=['build','run','both']);parser.add_argument('roots',nargs='*',type=int)
arg=parser.parse_args();v=arg.sites;rev=arg.order=='reverse';board=front/f'board{v}_general'
inputs=here/('seventeen_board' if v==17 else 'eighteen_board')
d=here/'conservative';d.mkdir(exist_ok=True)
mode=f'{v}_{arg.order}';exe=d/mode
sources={17:['root17board.cpp','check17board.cpp'],18:['reciprocal_board18.cpp','check18.cpp']}
if arg.action in ('build','both'):
    source=inputs/sources[v][int(rev)]
    flags=f'BOARD_SIZE={v} EXACT_TAIL ROOT_ORBITS SELECT_LABELS THIRD_STAR UNIVERSAL_FLAGS PARTIAL_PRICES SECOND_ORBITS FAST_CAPACITY DONOR_SELECTION FAST_COLORS FAST_SIGNATURES ROLE_PRICES NEW_EDGE_CEILINGS COMPACT_ORBITS MATE_CORE FAST_TAIL_COUNTS DYNAMIC_TAIL PARTNER12 GENERAL_RECIPROCAL RECIPROCAL_PRICES ROOT_EDGE_SCORES SECOND_EDGE_SCORES LOCAL_SHORE12 ALL_TWELVE_CLOSED SEGMENT_JOURNAL'.split()
    if rev:flags+=['ALT_ORDER']
    else:flags+=['RELAX_LAST_DP']
    assert 'TRACK_SHORE_PRICES' not in flags
    command=['g++','-std=c++20','-O3','-march=native','-I'+str(board),'-I'+str(old),*['-D'+x for x in flags],str(source),'-o',str(exe)]
    (d/f'{mode}.flags').write_text(' '.join(flags)+'\n')
    subprocess.run(command,check=True)
if arg.action in ('run','both'):
    suffix='_second' if rev else ''
    paths=[exe,inputs/f'exact{suffix}.txt',inputs/f'role{suffix}.txt',board/'pairwide_links.txt',board/'role_score_low.txt']
    if v==17:
        paths.extend(board/name for name in ['reciprocal_14.txt','reciprocal_14_graphs.txt','extended_tables/reciprocal_14_weights.txt','extended_tables/reciprocal_14_corners.txt','edge_scores.txt'])
    else:
        paths.extend(inputs/name for name in ['reciprocal_14.txt','reciprocal_14_corners.txt','reciprocal_14_weights.txt','reciprocal_14_graphs.txt','edge_scores.txt'])
        if not rev:paths.extend([inputs/'board_cubes.txt',old/'tokens.txt'])
    key=hashlib.sha256(b''.join(hashlib.sha256(p.read_bytes()).digest() for p in paths)).hexdigest()
    stream=os.environ.get('SUNFLOWER_SAFE_STREAM','')
    if stream:assert stream.isalnum()
    for i in arg.roots or [5,8,0,3,1,10,9,2,4,6,7]:
        pref=d/f'{mode}_{i}_{key[:12]}{("_"+stream) if stream else ""}';seg=pref.with_suffix('.segments');token=f'{key} 55 17 {i} -1'
        if not seg.exists():seg.write_text(token+'\n')
        start=time.time();out=pref.with_suffix('.out')
        with out.open('w') as f:
            subprocess.run([exe,'55','17',str(i),'-1'],cwd=board,stdout=f,check=True,env=dict(os.environ,SUN18_MINIMUM_LOWER='8',SUN18_MINIMUM_UPPER='11',SUNFLOWER_SEGMENT_FILE=str(seg),SUNFLOWER_SEGMENT_KEY=token))
        print(i,out.read_text().splitlines()[-1],'wall seconds',round(time.time()-start),flush=True)
