"""Collect compiler output and fail closed on undeclared axiom dependencies."""
from pathlib import Path
import os,subprocess,hashlib,re,json
here=Path(__file__).resolve().parent
old=here.parents[1]/'frontier20261127/structure/lean_receipt.json'
info=json.loads(old.read_text());tool=Path(info['tool']);proj=next(p for p in tool.parents if p.name=='erdos20')/'upstream/sunflower-lean'
paths=sorted((proj/'.lake/packages').glob('*/.lake/build/lib/lean'))
import sys
name=sys.argv[1] if len(sys.argv)>1 else 'Extension'
assert name in ('Extension','NearFull','PeakShare','FullShore','Endpoint','RowCredit')
log='row_credit.log' if name=='RowCredit' else 'endpoint.log' if name=='Endpoint' else 'full_shore.log' if name=='FullShore' else 'compile.log' if name=='Extension' else 'peak_share.log' if name=='PeakShare' else 'near_full.log'
receipt='row_credit_receipt.json' if name=='RowCredit' else 'endpoint_receipt.json' if name=='Endpoint' else 'full_shore_receipt.json' if name=='FullShore' else 'receipt.json' if name=='Extension' else 'peak_share_receipt.json' if name=='PeakShare' else 'near_full_receipt.json'
cmd=[str(tool),'-o',name+'.olean',name+'.lean']
r=subprocess.run(cmd,cwd=here,env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[here,*paths]))),capture_output=True,text=True)
out=r.stdout+r.stderr
(here/log).write_text(out);print(out,end='');assert r.returncode==0
targets=['pair_credit','row_credit'] if name=='RowCredit' else ['size55_iff_upper54','upper54_of_shore_bounds'] if name=='Endpoint' else ['same_neighbors','empty_trace_bound'] if name=='FullShore' else ['insert_free','outside_blocked','competing_extensions'] if name=='Extension' else ['shares_le','exists_small_share'] if name=='PeakShare' else ['full_meets_near']
deps={}
for t in targets:
    m=re.search(("'FourSetCredit." if name=='RowCredit' else "'FourSetEndpoint." if name in ("Extension","Endpoint") else "'FourSetPeaks." if name=="PeakShare" else "'FourSetShore." if name=="FullShore" else "'FourSetGraph.")+t+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out)
    assert m,t
    dep={x.strip() for x in (m[1] or '').split(',') if x.strip()}
    assert dep<=set(info['allow']);deps[t]=sorted(dep)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
(here/receipt).write_text(json.dumps(dict(version=subprocess.check_output([tool,'--version'],text=True).strip(),
    lock=sha(proj/'lake-manifest.json'),source=sha(here/(name+'.lean')),command=cmd,output=sha(here/log),
    axioms=deps,upper55=('explicit theorem parameter' if name=='Extension' else 'unused')),indent=2)+'\n')
