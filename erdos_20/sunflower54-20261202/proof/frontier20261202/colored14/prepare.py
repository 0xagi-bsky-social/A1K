"""Regenerate all sixteen exact trace cells, including rows with no maximum point."""
from pathlib import Path
from struct import Struct
import subprocess
p=Path(__file__).resolve().parent
base=p.parent/'fourteen'
header=Struct('<III');row=Struct('<11H');ids=Struct('<4H')
with (base/'spectrum_domain17.bin').open('rb') as source,(p/'tokens17.bin').open('wb') as out:
    n,nr,ns=header.unpack(source.read(header.size));source.seek(32*ns,1)
    for line in row.iter_unpack(source.read()):
        if line[0]>=1:out.write(ids.pack(*line[1:5]))
subprocess.run([base/'row_traces','55',p.parents[1]/'frontier20261120_push/next/tokens.txt',p/'tokens17.bin',p/'cells17.bin'],check=True)
