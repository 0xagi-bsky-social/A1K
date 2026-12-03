"""Fetch primary manuscripts and the Lean source supplement from named article records."""
from refresh import folder,fetch,z,url
from concurrent.futures import ThreadPoolExecutor
import json
sources={'r25_page2':url(z,q='sunflower AND created:[2026-11-27 TO 2026-12-02]',size=25,page=2)}
for row in json.loads((folder/'responses/zenodo_r25').read_text())['hits']['hits']:
    for f in row.get('files',[]):
        if row['id']==24683785: name='weighted.pdf'
        elif row['id']==24683850:name='lean-source.zip'
        elif row['id']==24718810 and f['key'].endswith('.tex'):name='matroids.tex'
        elif row['id']==24722358 and f['key'].endswith('.tex'):name='strong.tex'
        else:continue
        sources[name]=f['links']['self']
if __name__=='__main__':
    with ThreadPoolExecutor(max_workers=3) as pool: records=dict(pool.map(fetch,sources.items()))
    (folder/'deposit_receipts.json').write_text(json.dumps(records,indent=2)+'\n')
    for k,v in records.items():print(k,v.get('status',v.get('error')))
