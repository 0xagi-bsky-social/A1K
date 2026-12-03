"""Reconstruct the reciprocal tables and individual row scores directly from incidences."""
from prepare18 import here,front,old,board,replace
from pathlib import Path
import subprocess,sys
src17=front/'board17_general'
def generate(script):
    # Apply the recorded independent verifier edits to the literal incidence decoder.
    statement=(src17/script).read_text().split('with TemporaryDirectory() as tmp:')[0]
    state={'__file__':str(src17/script)};exec(compile(statement,str(src17/script),'exec'),state)
    return state['code']
def reciprocal():
    text=generate('replay_extended.py').replace('[16]','[17]').replace('<16;','<17;').replace('used>>16','used>>17').replace('if(d<1||d>18)','if(d<1||d>14)').replace('cap<=18','cap<=14').replace('extended_tables/reciprocal_', 'reciprocal_')
    p=here/'verify_cof18.cpp';p.write_text(text);exe=here/'verify_cof18'
    subprocess.run(['g++','-O3','-std=c++20','-march=native',str(p),'-o',str(exe)],check=True)
    subprocess.run([str(exe),str(board/'all_links.txt'),'reciprocal_14.txt','reciprocal_14_graphs.txt'],cwd=here,check=True)
def edge():
    text=generate('replay_edge_scores.py').replace('if(d<=18)for','if(d<=14)for')
    p=here/'verify_edge18.cpp';p.write_text(text);exe=here/'verify_edge18'
    subprocess.run(['g++','-O3','-std=c++20','-march=native','-DCHECK_BOARD=18',str(p),'-o',str(exe)],check=True)
    subprocess.run([str(exe),str(board/'all_links.txt'),str(board/'all_two_marks18.txt')],cwd=here,check=True)
if __name__=='__main__':
    for t in sys.argv[1:]:{'reciprocal':reciprocal,'edge':edge}[t]()
