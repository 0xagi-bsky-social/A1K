from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys
from replay_corner import old,here
def run(files):
    tight='--tight' in files;files=[f for f in files if f!='--tight']
    with TemporaryDirectory() as t:
        tmp=Path(t);check=tmp/'check';src=tmp/'partial';dst=tmp/'full'
        subprocess.run(['c++','-std=c++20','-O2',here/'check_corner.cpp','-o',check],check=True)
        for name in files:
            a=json.loads((here/name).read_text())
            n,m,s,h=[a[k] for k in ('members','maximum','support_cap','strength')]
            cut,base=next((j,f) for j in (7,6,5) if (f:=here/f'corner_{n}_{m}_{j}_0_{s}_s{h}.json').exists())
            y=json.loads(base.read_text());src.write_text(' '.join(map(str,[n,m,cut,0,s,h,a['scale'],len(y),*y])))
            dst.write_text(' '.join(map(str,[a['moment_price'],a['maximum_price'],*a['token_prices']])))
            raw=here/'all56_cap18.bin' if n==56 else here.parent/'support/all55_cap18.bin'
            prefix=[check,old/'tokens.txt',old/'stars.txt',raw,src]
            if tight:
                y=json.loads((here/f'tight_{n}_{m}_{s}_s{h}.json').read_text())
                proof=tmp/'separation';proof.write_text(' '.join(map(str,y)))
                subprocess.run([*prefix,'tight',dst,str(s),proof],check=True)
            else:subprocess.run([*prefix,'full',dst,str(a['upper'])],check=True)
if __name__=='__main__':run(sys.argv[1:])
