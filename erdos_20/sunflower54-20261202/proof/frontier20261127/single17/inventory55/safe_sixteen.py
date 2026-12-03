"""Direct 55/16-site census at a seventeen-point using only the degree-volume lower bound seven."""
from pathlib import Path
import hashlib,os,subprocess,sys,time
here=Path(__file__).resolve().parent;front=here.parents[1];old=front.parent/'frontier20261120_push/next'
safe=here/'conservative';safe.mkdir(exist_ok=True);exe=safe/'16_standard'
if sys.argv[1] in ('build','both'):
    source=(old/'pair14.cpp').read_text()
    key='D=root.d;ecap=D>=19?17:D;';assert source.count(key)==1
    source=source.replace(key,'assert(V==16&&N==55&&root.d==17);D=root.d;ecap=14;')
    # The full seventeen set is also treated at its genuine degree; all other degrees are below it.
    cc=safe/'16_standard.cpp';cc.write_text(source)
    flags='BOARD_SIZE=16 EXACT_TAIL ROOT_ORBITS SELECT_LABELS THIRD_STAR UNIVERSAL_FLAGS PARTIAL_PRICES SECOND_ORBITS FAST_CAPACITY DONOR_SELECTION FAST_COLORS FAST_SIGNATURES ROLE_PRICES COMPACT_ORBITS MATE_CORE FAST_TAIL_COUNTS DYNAMIC_TAIL PARTNER12 SEGMENT_JOURNAL'.split()
    assert all(x not in flags for x in ('TRACK_SHORE_PRICES','LOCAL_SHORE12','NEW_EDGE_CEILINGS','RELAX_LAST_DP'))
    (safe/'16_standard.flags').write_text(' '.join(flags)+'\n')
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(old),*['-D'+k for k in flags],str(cc),'-o',str(exe)],check=True)
if sys.argv[1] in ('run','both'):
    files=[exe,*(old/a for a in ('pairwide_links.txt','role_score_low.txt','all_two_marks16.txt','roles_two_marks16.txt'))]
    key=hashlib.sha256(b''.join(hashlib.sha256(f.read_bytes()).digest() for f in files)).hexdigest()
    for i in map(int,sys.argv[2:]) if sys.argv[2:] else range(11):
        out=safe/f'16_standard_{i}_{key[:12]}.out';journal=out.with_suffix('.segments');token=f'{key} 55 17 {i} -1'
        if not journal.exists():journal.write_text(token+'\n')
        t=time.time()
        with out.open('w') as f:subprocess.run([exe,'55','17',str(i),'-1'],cwd=old,stdout=f,check=True,env=dict(os.environ,SUNFLOWER_SEGMENT_FILE=str(journal),SUNFLOWER_SEGMENT_KEY=token))
        print(i,out.read_text().strip().splitlines()[-1],'wall seconds',round(time.time()-t),flush=True)
