"""Recompute signed prices using only the independent edge ceiling of 521 on 17 points."""
from pathlib import Path
p=Path(__file__).resolve().parent
s=(p/'replay19_prices.py').read_text().replace('replay19_prices','replay521').replace('spectrum19_certificates','spectrum521_certificates').replace('spectrum19_witnesses','spectrum521_witnesses').replace('replay19_spectra','replay521_spectra')
a="exe=p/'replay521'"
s=s.replace(a,"s=s.replace('limit=12216','limit=12228').replace('assert(delta>=1);','if(delta<3)return;').replace('long long maxr=-(1ll<<60),value=6*C.eta;','long long maxr=-(1ll<<60),value=18*C.eta;').replace('value<12216*C.scale','value<12228*C.scale')\n"+a)
exec(compile(s,str(p/'replay521.py'),'exec'),{'__file__':str(p/'replay521.py'),'__name__':'__main__'})
