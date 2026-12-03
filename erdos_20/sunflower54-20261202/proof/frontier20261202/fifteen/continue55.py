"""Start the remaining physical roots when the pilot batch reaches its last root."""
import sys,subprocess,time
from pathlib import Path
folder=Path(__file__).resolve().parent
v=int(sys.argv[1])
pilot={66,31,11,29,35,5,6,7,8,20,2,3,12,21,61}
while f'starting {v} 61' not in (folder/f'forced{v}.log').read_text().splitlines():
    time.sleep(25)
order=[i for i in range(67) if i not in pilot]
subprocess.run([sys.executable,'-u',str(folder/'at55.py'),str(v),*map(str,order),'--forced','--coupled'],check=True)
