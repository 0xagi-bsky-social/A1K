"""Reprice the existing finite support model after the degree-two exclusion."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent;sibling=HERE.parent/'support'
path=sibling/'project_support.py';code=path.read_text()
old='        if d>cap:continue'
assert code.count(old)==1
code=code.replace(old,'        if d>cap or d<3:continue')
old='    for ts in raw.tolist():'
assert code.count(old)==1
code=code.replace(old,'    raw=raw[degree[raw].min(axis=1)>=3]\n'+old)
code=code.replace("p=Q/f'bound_{n}_{cap}_{unique}{suffix}.json'","p=DEST/'min_three_support.json'")
ns={'__file__':str(path),'__name__':'support_research','DEST':HERE}
sys.path.insert(0,str(sibling));exec(compile(code,str(path),'exec'),ns)
if __name__=='__main__':ns['run'](56,14,17,sys.argv[1])
