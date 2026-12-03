"""Retry capped and indexed endpoints; preserve every earlier receipt."""
from refresh import fetch, folder, url, z, cr
from concurrent.futures import ThreadPoolExecutor
import json
urls={
    'zenodo_f25':url(z,q='"sunflower-free"',size=25,page=1),
    'zenodo_u25':url(z,q='"sunflower" AND "four-uniform"',size=25,page=1),
    'zenodo_d25':url(z,q='"Delta-system" AND "petals"',size=25,page=1),
    'zenodo_r25':url(z,q='sunflower AND created:[2026-11-27 TO 2026-12-02]',size=25,page=1),
    'cr_short':url(cr,**{'query.title':'sunflower-free','filter':'from-pub-date:2026-11-27,until-pub-date:2026-12-02','rows':25,'select':'title,DOI,published'}),
    'openalex_2':url('https://api.openalex.org/works',filter='title.search:sunflower,from_publication_date:2026-01-01',search='sunflower-free families',per_page=100,page=2),
    'derandom':'https://arxiv.org/abs/2611.23109',
    'set_like':'https://www.aimsciences.org/article/doi/10.3934/amc.2026.101093',
    'airr_head':'https://api.github.com/repos/lluiseriksson/sunflower-base-certificates/commits/v1.0.0',
    'airr_current_head':'https://api.github.com/repos/lluiseriksson/sunflower-base-certificates/commits?per_page=1',
}
if __name__=='__main__':
    with ThreadPoolExecutor(max_workers=3) as pool:
        records=dict(pool.map(fetch,urls.items()))
    (folder/'supplement_receipts.json').write_text(json.dumps(records,indent=2)+'\n')
    for key,r in records.items():print(key,r.get('status',r.get('error')))
