"""Compare direct canonical augmentation with the disjoint split according to an intersecting nine."""
from catalogue import P,physical
from collections import Counter
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

def rows(path):
    return Counter(tuple(map(int,line.split())) for line in path.open())

def main():
    with TemporaryDirectory() as folder:
        work=Path(folder)
        exe=work/'augment'
        run(['c++','-O3','-std=c++20',P.parent/'stars'/'high_links.cpp','-o',exe],check=True)
        run([exe,P/'rank3'/'eligible_16.txt','16','20','--allow-intersecting-nine'],cwd=work,check=True)
        for d in range(10,21):
            direct=rows((P/'rank3' if d<=16 else work)/f'eligible_{d}.txt')
            split=Counter(physical(d))
            assert direct==split and all(n==1 for n in direct.values())
            print('degree',d,'matching literal canonical representatives',len(direct))
if __name__=='__main__':main()
