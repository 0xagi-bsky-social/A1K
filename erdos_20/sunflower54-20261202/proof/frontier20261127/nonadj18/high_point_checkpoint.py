"""Check completeness and tie the noncooccurring and cooccurring high-point results together."""
import ast,json,subprocess,sys
from pathlib import Path
H=Path(__file__).resolve().parent
def replay(folder,name,pairs,boards,cases):
    last=(folder/name).read_text().strip().splitlines()[-1]
    truth=ast.literal_eval(last.split('verified',1)[1].strip())
    assert truth.get('remaining',0)==0 and truth['certificates']==cases and truth['role_pairs']==pairs and truth['boards']==boards
    return truth
def prices(folder):
    total=ready=allroles=0
    for item in (folder/'tasks.txt').read_text().splitlines():
        name=item.split()[0];sub=folder/name
        raw=(sub/'results.log').read_text().splitlines()
        status=raw[-1].split();assert status[:2]==['summary',name]
        count=int(status[-1])
        allowed={tuple(map(int,s.split()[1:4])) for s in raw[:-1] if s.startswith('open ')}
        assert count==len(allowed);allroles+=1
        if not count:continue
        for fn in ('fast.jsonl','tight.jsonl'):
            f=sub/fn
            if not f.exists():continue
            text=f.read_text();lines=text.splitlines()
            if not text.endswith('\n') or len(lines)!=count:continue
            objs=[json.loads(l) for l in lines]
            assert {tuple(o['case']) for o in objs}==allowed
            if all('prices' in o and o['cost']<o['den']*o['goal'] for o in objs):ready+=count
            break
        total+=count
    assert ready==total
    return allroles,total
def main():
    subprocess.run([sys.executable,H/'check_receipts.py'],stdout=subprocess.DEVNULL,check=True)
    subprocess.run([sys.executable,H/'nonadjacent17'/'compare.py','--full'],stdout=subprocess.DEVNULL,check=True)
    for directory,pairs,boards,n,file in (
        ('adjacent',35,781,1653,'replay.log'),
        ('adjacent17',161,5455,27016,'replay.log'),
        ('adjacent17pair',268,18623,86845,'priority_replay.log'),
    ):
        D=H/directory
        assert prices(D)==(pairs,n)
        if directory=='adjacent17pair':
            from importlib.util import spec_from_file_location,module_from_spec
            spec=spec_from_file_location('joint_role_receipts',D/'join_replays.py')
            module=module_from_spec(spec);spec.loader.exec_module(module)
            totals=module.run(full=True)
            assert (totals['role_pairs'],totals['boards'],totals['certificates'])==(pairs,boards,n)
        else:print(directory,replay(D,file,pairs,boards,n))
    print('At order at least 55, there is at most one point of degree 17 or larger. This ordinary result uses the previously verified high-point and intersecting-family bounds.')
if __name__=='__main__':main()
