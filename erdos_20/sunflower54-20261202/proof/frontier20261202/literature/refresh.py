"""Read-only bibliographic snapshot for the December 2 finite sunflower search."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen

folder = Path(__file__).resolve().parent
def url(site, **params):
    return site + '?' + urlencode(params)

arxiv = 'https://export.arxiv.org/api/query'
z = 'https://zenodo.org/api/records'
dc = 'https://api.datacite.org/dois'
hal = 'https://api.archives-ouvertes.fr/search/'
oa = 'https://api.openalex.org/works'
cr = 'https://api.crossref.org/works'
date_range = '[202611270000 TO 202612022359]'
terms = '(all:sunflower OR ti:"delta-system" OR ti:"delta systems" OR ti:"delta-systems")'
queries = {
    'arxiv_submitted':url(arxiv,search_query=terms+' AND (cat:math.CO OR cat:cs.CC OR cat:cs.DM) AND submittedDate:'+date_range, max_results=250),
    'arxiv_updated':url(arxiv,search_query=terms+' AND (cat:math.CO OR cat:cs.CC OR cat:cs.DM) AND lastUpdatedDate:'+date_range, max_results=250),
    'arxiv_title':url(arxiv,search_query='(ti:sunflower OR ti:sunflowers) AND cat:math.CO',sortBy='lastUpdatedDate',sortOrder='descending',max_results=100),
    'arxiv_list':'https://arxiv.org/list/math.CO/recent?show=2000&skip=0',
    'arxiv_axante':'https://arxiv.org/abs/2609.06175',
    'arxiv_wood':'https://arxiv.org/abs/2611.13495',
    'zenodo_a1k':z+'/23647893/versions/latest',
    'zenodo_mitchell':z+'/20693260/versions/latest',
    'zenodo_sunflower_free':url(z,q='"sunflower-free"',size=100),
    'zenodo_four_uniform':url(z,q='"sunflower" AND "four-uniform"',size=100),
    'zenodo_delta':url(z,q='"Delta-system" AND "petals"',size=100),
    'zenodo_new':url(z,q='sunflower AND created:[2026-11-27 TO 2026-12-02]',size=100),
    'datacite_a1k':dc+'/10.5281/zenodo.23647893',
    'datacite_mitchell':dc+'/10.5281/zenodo.20693260',
    'datacite':url(dc,query='titles.title:(sunflower AND (uniform OR extremal OR intersections OR "set families" OR "four-element"))',sort='-created',**{'page[size]':100}),
    'hal':url(hal,q='title_t:sunflower* AND (domain_s:math* OR title_t:famil*)',fl='title_s,uri_s,producedDate_s',rows=100,wt='json'),
    'osf':url('https://api.osf.io/v2/preprints/',**{'filter[title][icontains]':'sunflower','page[size]':100}),
    'crossref':url(cr,**{'query.bibliographic':'four-uniform three-sunflower-free extremal families','rows':100,'select':'title,DOI,published'}),
    'crossref_new':url(cr,**{'query.bibliographic':'sunflower set families delta systems', 'filter':'from-online-pub-date:2026-11-27,until-online-pub-date:2026-12-02','rows':100,'select':'title,DOI,published'}),
    'openalex':url(oa,filter='title.search:sunflower,from_publication_date:2026-01-01',search='sunflower-free families',per_page=100),
    'core':url('https://api.core.ac.uk/v3/search/works',q='title:"sunflower-free"',limit=50),
    'europepmc':url('https://www.ebi.ac.uk/europepmc/webservices/rest/search',query='TITLE:"sunflower-free" AND (family OR families)',format='json',pageSize=50),
    'hexagon':'https://hexagonmath.org/2611.00552v1',
    'axioms_head':'https://api.github.com/repos/bogdan27182/sunflower-paper/commits?per_page=1',
    'babanskyy_head':'https://api.github.com/repos/aconsciousfractal/Four-Uniform-Three-Sunflower-Bound/commits?per_page=1',
    'openai_head':'https://api.github.com/repos/openai/math/commits?per_page=1',
    'airr':'https://airr.science/papers/ARR-2026-47K7CK23GX8CAR3W/versions/v1/',
    'zenodo_capacity':z+'/24405687/versions/latest',
    'openai_scope':'https://raw.githubusercontent.com/openai/math/main/lean/docs/379.md',
    'openai_paper':'https://raw.githubusercontent.com/openai/math/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026/build/main.tex',
}
def fetch(item):
    key,uri=item
    receipt={'url':uri,'timestamp_utc':datetime.now(timezone.utc).isoformat()}
    try:
        request=Request(uri,headers={'User-Agent':'Mathematics-bibliographic-research/1.0'})
        with urlopen(request, timeout=30) as response:
            raw=response.read(8_000_001)
            if len(raw)>8_000_000: raise ValueError('response exceeded archival bound')
            receipt.update(status=response.status,mime=response.headers.get_content_type(),response_url=response.geturl(),size=len(raw),sha256=sha256(raw).hexdigest())
            (folder/'responses'/key).write_bytes(raw)
    except Exception as error:
        receipt['error']=str(error)
    return key,receipt
if __name__=='__main__':
    (folder/'responses').mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=4) as pool:
        receipts=dict(pool.map(fetch,queries.items()))
    (folder/'native_receipts.json').write_text(json.dumps(receipts,indent=2)+'\n')
    for name,r in receipts.items():print(name,r.get('status',r.get('error')),r.get('size',''))
