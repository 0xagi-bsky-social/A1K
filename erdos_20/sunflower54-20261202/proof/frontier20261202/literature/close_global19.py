"""Commit the no-nineteen-neighborhood theorem only after complete reconciliation with zero residuals."""
from pathlib import Path
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
subprocess.run([sys.executable,str(p/'global19_coverage.py'),'--commit'],check=True,stdout=subprocess.DEVNULL)
r=json.loads((p/'global19_full_stage.json').read_bytes())
assert all(z['open']==0 and z['covered']==z['domain'] for z in r['degrees'].values())
assert sum(z['domain']for z in r['degrees'].values())==58364
for d,n in ((9,12968),(10,11390),(11,5459)):
    assert f'isomorphism types {n} catalogue equality verified' in (p/'link_domain11.log').read_text()
    z=r['degrees'][f'13_d{d}'];old=json.loads((p/'nineteen13_complete.json').read_bytes())['degrees'][str(d)]
    assert z['nodes']==old['nodes'] and z['marked']==old['completions']
assert (p/'nineteen13_m16_price8.log').read_text().strip()=='witnesses 2133 closed 2133 open 0 finished_input 1'
assert (p/'nineteen14_all_used_gen8.log').read_text().splitlines()[-1].endswith('nodes 16754163 witnesses 0')
assert (p/'nineteen14_all_used_price8.log').read_text().strip()=='witnesses 0 closed 0 open 0 finished_input 1'
binaries=json.loads((p/'global19_binaries.json').read_bytes())['replays']
for fn,data in binaries.items():assert data['binary']==sha(Path('/tmp')/fn)
lean=json.loads((p/'palette_lean.json').read_bytes())
assert lean['source_sha256']==sha(p/'PaletteBlock.lean') and set(lean['axioms'])=={'Quot.sound','Classical.choice','propext'}
certs=['global19_full_stage.json','global19_binaries.json','link_domain11.log','global_palette_check.log','palette_lean.json',
       'nineteen13_m16_price8.log','nineteen14_all_used_gen8.log','nineteen14_all_used_price8.log','nineteen13_complete.json','ten_dominance19.log','global19_reference.json']
record=dict(degrees=r['degrees'],root_board_pairs=sum(z['domain'] for z in r['degrees'].values()),
            nodes=sum(z['nodes']for z in r['degrees'].values()),marked=sum(z['marked']for z in r['degrees'].values()),
            open=0,degree8_marked_separately=2133,artifacts={f:sha(p/f)for f in certs})
f=p/'no_global19.json';f.write_text(json.dumps(record,indent=2)+'\n')
table=['| Actual shore board | Maximum shore point degree | Root classes | Traversal nodes | Marked neighborhoods | Remaining |',
       '| --- | ---: | ---: | ---: | ---: | ---: |']
for b in (13,14):
    label='At most thirteen sites' if b==13 else 'Exactly fourteen sites'
    for d in (9,10,11):
        z=r['degrees'][f'{b}_d{d}']
        table.append(f"| {label} | {d} | {z['domain']:,} | {z['nodes']:,} | {z['marked']:,} | {z['open']} |")
doc=[
    '# No nineteen-row neighborhood in the remaining size-55 sector',
    'Suppose that F is an ordinary three-sunflower-free family of 55 four-sets on eighteen occupied points, with maximum point degree sixteen. No member of F has nineteen disjoint neighbors.',
    'The proof fixes a putative defining row R, its full neighborhood H and a point of maximum degree within H. An independently regenerated catalogue covers all triple links on thirteen satellites. The neighborhood has at most fourteen sites and maximum degree at most eleven. Degrees at most seven contradict the sharp independent extremum seventeen. Degree eight has 2,133 marks on the smaller board, all excluded, and none on exactly fourteen sites. In degree ten the minimum-weight rooted triple system gives a direct contradiction. The doubled-pentagon reduction, including its one-missing-copy case, applies on both boards. [Mathematical reductions and exterior inequalities](GLOBAL_NINETEEN_WORKING.md) · [Independent link inventory](link_domain11.log) · [Degree-eight evidence](NO_NINETEEN_17_14.md) · [Pentagonal obstruction](GLOBAL_NEAR_DOUBLE19.md)',
    '\n'.join(table),
    f"The two degree-ten entries each include the analytically excluded root. The six domains cover {record['root_board_pairs']:,} root–board pairs. The generator visits {record['nodes']:,} nodes and produces {record['marked']:,} marked neighborhoods. Every marked neighborhood fails a necessary integer exterior bound for size 55. The smaller-board generation streams also match the earlier computation for seventeen ambient sites, shard by shard, byte for byte. The four exact checker and generator binaries match independent recompilation. [Terminal reconciliation](no_global19.json) · [Domains and commitments](global19_full_stage.json) · [Binary reproduction](global19_binaries.json) · [Reconciliation source](close_global19.py)",
    'The independent proof that every remaining size-55 family must have such a neighborhood gives a contradiction. Together with the exclusions of the other support and degree sectors and the classical 54-row witness, this proves the ordinary four-uniform, three-petal extremum equals 54. This is an ordinary computer-assisted proof using the stated prior classifications. The full enumeration and its composition have no end-to-end Lean certificate here. [Existence of a nineteen-neighborhood](../sixteen/REQUIRED_NINETEEN_55.md) · [Other sectors and dependencies](../UPPER55.md) · [Concrete kernel-checked lower witness](../../frontier20261107/research/target56/lower/README.md)']
(p/'NO_NINETEEN_55.md').write_text('\n\n'.join(doc)+'\n')
print('global nineteen-row neighborhood impossibility, degree 9–11: root-board pairs',record['root_board_pairs'],'nodes',record['nodes'],'marked',record['marked'],'zero remaining')
print('degree eight treated separately: 2,133 marked on the padded thirteen-site board, none on exactly fourteen sites')
