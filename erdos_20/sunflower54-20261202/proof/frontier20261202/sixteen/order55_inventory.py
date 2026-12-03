"""Collect completed 55/18 degree-sixteen root exclusions, with their input commitments."""
import json
from coverage import here,ord17,rec,b18,q,shore,key,journal,read_result,load_catalogue


def collect():
    roots=load_catalogue(b18/'all_links.txt')
    assert roots==load_catalogue(b18/'pairwide_links.txt') and len(roots)==37
    old=key([q/'.compiler_tmp/ordinary55sixteen18',b18/'role_score_low.txt',ord17/'anchor55.txt',
             *(b18/s for s in ('all_links.txt','all_two_marks18.txt','roles_two_marks18.txt'))],False)
    assert old.startswith('bf3faaec2d7c')
    def inputs(e,i=None,mode=None):
        files=[here/f'order55_{e}'] if mode is None else [here/mode,here/f'donors_{i}.txt']
        if mode in ('framed','capped'):files.append(here/f'frames_{i}.txt')
        if mode=='capped':files.append(here/f'mate_bound_{i}.txt')
        return files+[here/'exact55.txt',here/'roles55.txt',here/'domain55.txt',ord17/'anchor_pair19.txt',ord17/'shared_pair19.txt',
                    b18/'role_score_low.txt',b18/('all_links.txt' if e<12 else 'pairwide_links.txt'),rec/'edge_scores.txt',
                    *(rec/f'reciprocal_15{s}.txt' for s in ('','_graphs','_corners','_weights'))]
    standard={e:key(inputs(e)) for e in (11,12)}
    seen={}
    for i,rows in enumerate(roots):
        count=max(rows).bit_length()
        if i in (27,36):
            c=old;path=shore/f'board18_55_16_{i}_{c[:12]}'
            assert 16+9*count+15*(17-count)<220
        else:
            e=12 if 16+11*count+15*(17-count)<220 else 11
            assert 16+(e-1)*count+15*(17-count)<220
            c=standard[e];path=here/f'root55_{i}_{c[:12]}'
            if not path.with_suffix('.out').exists() or not path.with_suffix('.out').stat().st_size:
                options=[]
                from pathlib import Path
                for kind,nfiles,exes in (('priority',16,('capped','capped12')),('second',17,('secondary11','secondary12')),('shore',17,('priced11','priced12'))):
                    for f in here.glob(f'{kind}_{i}_*.out'):
                        if not f.stat().st_size or not f.read_text().splitlines()[-1].startswith(f'result 55 16 {i} -1 '):continue
                        files=[Path(l) for l in f.with_suffix('.inputs').read_text().splitlines()]
                        assert len(files)==nfiles and files[0].name in exes
                        z=key(files);candidate=here/f'{kind}_{i}_{z[:12]}';assert candidate.with_suffix('.out')==f
                        options.append((z,candidate))
                for mode in ('covered','framed','capped'):
                    matches=[f for f in here.glob(f'{mode}_{i}_*.out') if f.stat().st_size and f.read_text().splitlines()[-1].startswith(f'result 55 16 {i} -1 ')]
                    if not matches:continue
                    assert len(matches)==1
                    z=key(inputs(11,i,mode));f=here/f'{mode}_{i}_{z[:12]}';assert f.with_suffix('.out')==matches[0]
                    options.append((z,f))
                for label,exes,name in (('mixed',('certified11','certified12'),'mixed_search'),('max19',('global19_11','global19_12'),'global19_search')):
                    for f in here.glob(f'{label}_{i}_*.out'):
                        if not f.stat().st_size or not f.read_text().splitlines()[-1].startswith(f'result 55 16 {i} -1 '):continue
                        materials=[Path(l) for l in f.with_suffix('.inputs').read_text().splitlines()]
                        assert len(materials)==20 and materials[0].name in exes
                        z=key(materials);base=here/f'{label}_{i}_{z[:12]}';assert base.with_suffix('.out')==f
                        options.append((z,base))
                if not options:continue
                c,path=options[0]
        _,v=read_result(path.with_suffix('.out'),55,i)
        seg=journal(path.with_suffix('.segments'),55,i,c,v)
        if path.name.startswith(('mixed_', 'max19_')):
            from pathlib import Path
            import importlib
            name='mixed_search' if path.name.startswith('mixed_') else 'global19_search'
            meta,ids,upstream,nb,counts=importlib.import_module(name).readprior(i)
            materials=[Path(l) for l in path.with_suffix('.inputs').read_text().splitlines()]
            assert meta==materials[17] and ids==materials[18] and counts[4]==0
            imported={tuple(map(int,l.split())) for l in ids.read_text().splitlines()}
            newset={tuple(map(int,l.split()[:2])) for l in path.with_suffix('.segments').read_text().splitlines()[1:]}
            assert len(imported)==nb and not imported.intersection(newset)
            v=[v[j]+counts[j] for j in range(5)]+[max(v[5],counts[5])];seg+=nb
        seen[i]=dict(path=str(path.with_suffix('.out')),commit=c,placements=v[2],open=v[4],segments=seg)
    result={'covered_roots':list(seen),'remaining_roots':sorted(set(range(37))-set(seen)),
            'placements':sum(r['placements'] for r in seen.values()),'segments':sum(r['segments'] for r in seen.values()),'checks':seen}
    (here/'order55_inventory.json').write_text(json.dumps(result,indent=2)+'\n')
    print('verified',len(seen),'of 37 with zero extensions, placements',result['placements'],'segments',result['segments'])
    print('closed',sorted(seen),'remaining',result['remaining_roots'])
if __name__=='__main__':collect()
