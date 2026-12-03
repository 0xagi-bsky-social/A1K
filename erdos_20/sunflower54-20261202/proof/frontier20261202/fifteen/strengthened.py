"""Use the board-specific propagated role certificates in the same physical root search."""
from pathlib import Path
import sys

folder=Path(__file__).resolve().parent
board=int(sys.argv[1])
raw=(folder/'at55.py').read_text()
raw=raw.replace("'forced55' if forced", "'degreecover55' if forced")
raw=raw.replace('mandatory.txt', f'role_cover{board}.txt')
if board==18:
    raw=raw.replace('minimumLower()==6&&minimumUpper()==12','minimumLower()==7&&minimumUpper()==12')
    raw=raw.replace("SUN18_MINIMUM_LOWER='6'", "SUN18_MINIMUM_LOWER='7'")
if board==17:
    raw=raw.replace('improves(4096,2)','improves(4096,1)')
sys.argv+=['--forced','--coupled']
if sys.argv[2]=='rest':
    completed=set()
    for f in folder.glob(f'55_{board}_*_*.out'):
        import re
        match=re.fullmatch(r'result 55 15 (\d+) -1 threshold \d+ alignments \d+ pruned \d+ leaves \d+ colored \d+ open 0 peak pool \d+\s*',f.read_text())
        if match:completed.add(int(match[1]))
    sys.argv[2:3]=list(map(str,[i for i in range(67)if i not in completed]))
exec(compile(raw,str(folder/'at55.py'),'exec'), {'__file__':str(folder/'at55.py'),'__name__':'__main__'})
