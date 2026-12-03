from pathlib import Path
import json,subprocess,sys
here=Path(__file__).resolve().parent
v=int(sys.argv[1]);prev=here.parents[1]/'frontier20261127';raw=prev.parent/'frontier20261120_push/next'
entries=sorted((here/'spectrum_prices').glob(f'{v}_*.json'))
target=here/f'frozen_prices{v}.txt'
with target.open('w') as out:
    for path in entries:
        c=json.loads(path.read_text());z=c['prices']
        print(*c['p'],c['scale'],c['eta'],len(z),*(v for pair in z.items() for v in pair),file=out)
with (here/f'integer_spectrum{v}.log').open('w') as out:
    subprocess.run([here/'check_spectra',str(v),raw,prev/'support/all55_cap18.bin',prev/'structure/opposite_pair_cases.txt',target],stdout=out,check=True)
