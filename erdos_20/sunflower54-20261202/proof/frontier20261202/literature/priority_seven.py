"""Public native metadata search for the precise bounded-degree intersecting extremum."""
from refresh import arxiv,z,dc,cr,hal,oa,folder,url,fetch,ThreadPoolExecutor,json
queries={
 'seventeen_arxiv':url(arxiv,search_query='(all:"sunflower-free" OR all:"delta-system") AND (all:"bounded degree" OR all:"maximum degree") AND (cat:math.CO OR cat:cs.DM)',max_results=100),
 'seventeen_zenodo':url(z,q='"sunflower-free" AND ("maximum degree" OR "point degree" OR "bounded degree")',size=25),
 'seventeen_datacite':url(dc,query='(titles.title:"sunflower-free" OR titles.title:"sunflowers") AND (descriptions.description:"maximum degree" OR descriptions.description:"point degree" OR descriptions.description:"bounded degree")',**{'page[size]':50}),
 'seventeen_hal':url(hal,q='(title_t:"sunflower-free" OR title_t:"sunflowers") AND (text:"maximum degree" OR text:"point degree")',wt='json',rows=50,fl='title_s,uri_s,abstract_s'),
 'seventeen_openalex':url(oa,search='sunflower-free intersecting four uniform maximum degree seven',per_page=25,select='id,title,doi,publication_year'),
 'seventeen_crossref':url(cr,**{'query.bibliographic':'sunflower-free intersecting four-uniform set families maximum point degree seven','rows':25,'select':'DOI,title,author,published'}),
 'seventeen_axante':'https://arxiv.org/html/2609.06175v1',
 'seventeen_ratio':'https://arxiv.org/abs/2607.02589',
}
if __name__=='__main__':
 with ThreadPoolExecutor(max_workers=3) as workers: data=dict(workers.map(fetch,queries.items()))
 (folder/'seventeen_receipts.json').write_text(json.dumps(data,indent=2)+'\n')
 for name,receipt in data.items():print(name,receipt.get('status',receipt.get('error')))
