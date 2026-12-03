from pathlib import Path
import sys
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'adjacent17'))
from domains17 import domains,shapes
if __name__=='__main__':
    domains.H=H
    domains.main(source=shapes())
