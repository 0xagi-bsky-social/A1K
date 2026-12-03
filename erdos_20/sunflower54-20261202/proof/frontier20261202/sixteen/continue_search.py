"""Resume uncompleted covered roots, using each actual donor certificate when available."""
from pathlib import Path
from time import sleep
from covered_search import here,run


def settled(i):
    for form in ('covered','root55'):
        for f in here.glob(f'{form}_{i}_*.out'):
            lines=f.read_text().splitlines()
            if lines and lines[-1].startswith(f'result 55 16 {i} -1 ') and ' open 0 ' in lines[-1]:return True
    return False


if __name__=='__main__':
    # The separate baseline worker owns 2,3,5,25,6,8,28,29,30,31,9,32.
    # The first covered worker owns 4. No worker writes the same journal.
    for i in [19,0,1,7,10,11,12,13,14,15,16,17,18,20,21,22,23,24,26,33,34,35]:
        while not settled(4):sleep(2)
        while not (here/f'donors_{i}.txt').exists():sleep(2)
        if not settled(i):run(i)
