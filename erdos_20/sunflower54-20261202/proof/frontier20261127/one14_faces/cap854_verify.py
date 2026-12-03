"""Rebuild the full physical projection subject to W<=854 at fourteen-degree sites."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parent;s=(p/'many_high_verify.py').read_text().split("if __name__=='__main__':")[0]
for a,b in [("folder=p/'many_high'","folder=p/'cap854'"),("14:858","14:854"),("gap=(a['slack']+7)//8*8","gap=(a['slack']+4+7)//8*8"),("if d in ns and caps[d]-w<=a['slack']","if d in ns and w<=caps[d] and caps[d]-w<=a['slack']")]:
 assert s.count(a)==1;s=s.replace(a,b)
scope={'__file__':str(p/'cap854_verify.py')};exec(s,scope)
if __name__=='__main__':
 for a in sys.argv[1:]:scope['run'](a)
