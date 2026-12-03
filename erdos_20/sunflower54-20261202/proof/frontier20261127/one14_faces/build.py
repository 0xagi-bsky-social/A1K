"""Materialize the 18-site marked-star catalogue, plus the independent graph-color verification."""
from pathlib import Path
import subprocess
here=Path(__file__).resolve().parent
old=here.parent/'price56_17'
catalogue=here.parents[1]/'frontier20261120_push/next/all_links.txt'
for stem in ('row_flags','verify_flags'):
    src=(old/f'{stem}.cpp').read_text()
    assert src.count('>16)continue')==1
    src=src.replace('>16)continue','>17)continue')
    out=here/f'{stem}.cpp';out.write_text(src)
    exe='/tmp/sun_unique14_'+stem
    subprocess.run(['g++','-O3','-std=c++20',out,'-o',exe],check=True)
    r=subprocess.run([exe,catalogue,here/'row_flags.txt'],text=True,capture_output=True,check=True)
    print(r.stdout,flush=True)
