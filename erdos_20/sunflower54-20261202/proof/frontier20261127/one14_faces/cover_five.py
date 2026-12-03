"""Require an unbroken chain of replayed price certificates for every physical five-star."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json,sys
from price import here,cases

def audit(cid,floor=11952):
    base=here/f'anchor{cid}_5';secondary=here/f'secondary{cid}_5_{7 if cid==113 else 6}'
    def artifact(path):return [str(path.relative_to(here)),sha256(path.read_bytes()).hexdigest()]
    def under(c):return c.get('empty') or c['upper']<floor*c['scale']
    roots={int(t[1]) for line in (here/'row_flags.txt').open() if (t:=line.split(None,3))[0]=='5'}
    assert roots==set(range(181));out={};n,ns=next((n,x) for i,n,x in cases() if i==cid);assert n==18 and ns[5]==1
    for i in sorted(roots):
        chain=[];f=base/f'root{i}.json';c=json.loads(f.read_text());chain.append(artifact(f));assert c['root']==[5,i]
        if under(c):
            chain.append(artifact(f.with_suffix(f'.verified_f{floor}')));out[i]=['primary',chain];continue
        f=secondary/f'limited{i}.json';c=json.loads(f.read_text());chain.append(artifact(f));assert c['root']==[5,i]
        chain.append(artifact(f.with_suffix('.bound' if c.get('open') else '.verified')))
        if under(c):out[i]=['secondary',chain];continue
        path=secondary/f'pinned{i}_f{floor}';f=path/'all.json';z=json.loads(f.read_text());chain.append(artifact(f))
        assert z['case']==cid and z['primary']==i and z['threshold']==floor and z['remaining']==[]
        assert z['closed']==list(range(z['compulsory_secondary_options']))
        for j in z['closed']:
            f=path/f'star{j}.json';price=json.loads(f.read_text());assert under(price) and price['second_option']==j
            chain.extend([artifact(f),artifact(f.with_suffix('.verified'))]);
        out[i]=['pinned',chain]
    result={'inventory':cid,'support':n,'floor':floor,'degrees':ns,'catalogue':artifact(here/'row_flags.txt'),'complete_five_roots':len(roots),'by_stage':dict(Counter(item[0] for item in out.values())),'links':out}
    (base/'complete_chains.json').write_text(json.dumps(result,separators=(',',':'))+'\n');print(cid,len(roots),result['by_stage'])
if __name__=='__main__':
    for cid in map(int,sys.argv[1:]):audit(cid)
