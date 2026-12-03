"""Separate the 17/15 spectra using W=12210+6D and odd D at least three."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parent
assert sys.argv[1]=='17'
s=(p/'spectrum19_prices.py').read_text()
s=s.replace("exec(a+'\\n'+b+'\\n'+c,env)","a=a.replace('if D<1','if D<3').replace('>=12216','>=12228')\nc=c.replace('12216','12228').replace('zeros(k),6','zeros(k),18').replace('+6*int','+18*int')\nexec(a+'\\n'+b+'\\n'+c,env)")
s=s.replace('spectrum19_certificates','spectrum521_certificates').replace('spectrum19_lp','spectrum521_lp')
exec(compile(s,str(p/'spectrum521.py'),'exec'),{'__file__':str(p/'spectrum521.py'),'__name__':'__main__'})
