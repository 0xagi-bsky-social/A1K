"""Complete the two cases on seventeen sites, preserving each donor's journal."""
import sys
from pathlib import Path
import cohigh,isolated
from search import here,sequence
def main():
    ids=sequence(17)
    for i in ids:
        print('pair of maxima',i,flush=True);cohigh.run(17,[str(i)])
        print('nonincident maxima',i,flush=True);isolated.run([str(i)])
if __name__=='__main__':main()
