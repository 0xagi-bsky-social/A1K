"""Reconcile every permissible 17-site, sole-degree-fourteen center with its completed search and data hashes."""
from pathlib import Path
import json,hashlib
from collections import Counter
p=Path(__file__).resolve().parent;home=p.parent/'board17_general';flags=p.parent/'price56_17/row_flags.txt'
weights={int(s[1]):int(s[2]) for l in flags.open() if (s:=l.split(None,3))[0]=='14'}
portfolio={};tot=Counter();used=Counter()
expected={}
files=['all_links.txt','pairwide_links.txt','role_score_low.txt','all_two_marks17.txt','roles_two_marks17.txt','edge_scores.txt','reciprocal_14.txt','reciprocal_14_graphs.txt','extended_tables/reciprocal_14_weights.txt','extended_tables/reciprocal_14_corners.txt']
def digest(f):return hashlib.sha256(f.read_bytes()).digest()
for k,name in [(546,'/tmp/sun_unique14_17_literal'),(544,'/tmp/sun_unique14_17_literal544')]:
 expected[k]=hashlib.sha256(b''.join(digest(f) for f in [Path(name)]+[home/f for f in files])).hexdigest()
for f in (p/'literal_results').glob('root*.json'):
 x=json.loads(f.read_text());j=x['index'];assert f.stem==f'root{j}' and j not in portfolio and x['N']==55 and x['degree']==14 and x['other_ceiling']==13 and weights[j]==x['W'];k=x.get('edge_cap',546)
 assert k in expected and x['sha256']==expected[k] and x['result']['open']==0
 portfolio[j]=k;used[k]+=1
 for key in ('alignments','leaves','colored','open'):tot[key]+=x['result'][key]
assert set(portfolio)==set(weights)==set(range(200));out={'unique_centres':len(portfolio),'edge_caps':dict(used),'program_and_data':expected,'terminal_counters':tot,'chosen_scope':portfolio}
(p/'h62/literal17_sole14_verified.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print({k:v for k,v in out.items() if k!='chosen_scope'})
