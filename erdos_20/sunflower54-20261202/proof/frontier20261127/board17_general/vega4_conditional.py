"""Replay the 13/14 degree regime, using the compulsory degree-13 donor at each label."""
from pathlib import Path
from subprocess import run
from sweep import HERE,physical
p=HERE.parents[1]/'frontier20261120_push/next'
src=(p/'pair14.cpp').read_text()
changes={
'lowerDegree=max(1,4*N-D-(V-2)*ecap);firstWeight=weight(root.f);':'assert(N==56 && D==14 && V==17); lowerDegree=13; firstWeight=weight(root.f);',
'int count=deficit/(ecap-e+1)+1;':'int count=e==13 ? 1 : deficit/(ecap-e+1)+1;',
'assert(D+(V-1)*ecap-accumulate(marked.begin(),marked.end(),':'assert(partner==13 || D+(V-1)*ecap-accumulate(marked.begin(),marked.end(),'
}
for a,b in changes.items():assert src.count(a)==1;src=src.replace(a,b)
out=Path('/tmp/sun_vega_conditional_n27.cpp');out.write_text(src)
flags='BOARD_SIZE=17 EXACT_TAIL ROOT_ORBITS SELECT_LABELS THIRD_STAR UNIVERSAL_FLAGS PARTIAL_PRICES SECOND_ORBITS FAST_CAPACITY RELAX_LAST_DP FAST_COLORS FAST_SIGNATURES ROLE_PRICES NEW_EDGE_CEILINGS COMPACT_ORBITS MATE_CORE FAST_TAIL_COUNTS DYNAMIC_TAIL GENERAL_RECIPROCAL RECIPROCAL_PRICES ROOT_EDGE_SCORES SECOND_EDGE_SCORES'.split()
exe=Path('/tmp/sun_vega_conditional_n27');run(['g++','-O3','-march=native','-std=c++20','-I'+str(p),*['-D'+f for f in flags],str(out),'-o',str(exe)],check=True)
for i in (152,178,195,130):
    res=run([str(exe),'56','14',str(i),'-1'],cwd=HERE,check=True,capture_output=True,text=True)
    line=res.stdout.splitlines()[-1];f=line.split();assert f[:5]==['result','56','14',str(i),'-1'] and int(f[f.index('open')+1])==0;print(line,flush=True)
print('all four maximum-weight roots excluded in 13/14 regime',flush=True)
