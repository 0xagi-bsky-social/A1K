from pathlib import Path
import json
O=Path(__file__).resolve().parent/'edge17';records=json.loads((O/'bounds.json').read_text());limits=[162,219,288,359,442,533,636,741,858,981,1116]
points=[(min(b//100000,sum(a*c for a,c in zip(n,limits))),n)for b,n in records]
for d in range(7,14):
    pool=[(w,n)for w,n in points if not any(n[:d-6])];w=max(a for a,n in pool);print('minimum point degree',d,'inventories',len(pool),'maximum moment',w,'minimum edges',(19836-w+11)//12)
