"""Rebuild and verify closed twenty-shore enumerations, refusing a single search-budget wildcard."""
import json,re,subprocess,sys,tempfile
from pathlib import Path
from twenty_ambient import ROOT,catalogue,build
from face import opt
def replay(level,which,name):
    with tempfile.TemporaryDirectory(prefix='sf20_') as tmp:
        base=Path(tmp);bin=base/'complete';out=base/'records'
        subprocess.run(['g++','-O3','-std=c++20',str(ROOT/'split_twenty.cpp'),'-o',str(bin)],check=True)
        check=subprocess.run([str(bin),str(ROOT),str(level),which,str(out)],capture_output=True,text=True,check=True)
        for line in check.stdout.splitlines():
            assert all(int(open_budget)==0 for k,n,w,open_budget in re.findall(r'\[(\d+),(\d+),(\d+),(\d+)\]',line))
        assert check.stdout.encode()==(ROOT/(name+'.log')).read_bytes()
        assert out.read_bytes()==(ROOT/(name+'.txt')).read_bytes()
    reps,raw=catalogue(name+'.txt')
    prices=json.loads((ROOT/(name+'_prices.json')).read_text());assert len(prices)==len(reps)
    for (d,m,r,H),z in zip(reps,prices):
        assert (d,m,r,H)==(z['degree'],z['model'],z['root'],tuple(z['shore']))
        R,eq,caps,need=build(d,m,r,H);upper,_,_=opt(R,eq,caps,z['dual'])
        assert need==z['need'] and upper==z['upper'] and upper<need
    print('all',which,'threshold',level,'literal roots',raw,'isomorphism classes',len(reps),'certified exclusions',len(prices),flush=True)
if __name__=='__main__':replay(int(sys.argv[1]),sys.argv[2],sys.argv[3])
