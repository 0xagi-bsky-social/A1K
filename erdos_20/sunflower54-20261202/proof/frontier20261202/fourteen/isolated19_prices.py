"""Color all peak points in the seven nonincident-peak spectra on seventeen sites."""
from pathlib import Path
import struct
import numpy as np
from spectrum_reduce import raw,T
from colorprice19 import main
from moment import profiles
p=Path(__file__).resolve().parent
f=p/'spectrum_domain17.bin'
if not f.exists():
    rr,dd,w,st,de,rc=raw(17)
    with f.with_suffix('.building').open('wb') as out:
        out.write(struct.pack('<III',len(T),len(rr),len(dd)))
        np.c_[dd,w,st].astype('<u2').tofile(out);np.c_[de,rr,rc].astype('<u2').tofile(out)
    f.with_suffix('.building').replace(f)
    del rr,dd,w,st,de,rc
for h in profiles(17):
    if h[5] in (2,3):
        print('spectrum',h,flush=True);main(17,h,14,True)
