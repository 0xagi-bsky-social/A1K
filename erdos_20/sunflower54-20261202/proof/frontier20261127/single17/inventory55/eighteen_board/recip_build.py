"""Construct reciprocal pair and edge-score tables with seventeen satellite labels."""
from pathlib import Path
import re,subprocess,sys
from prepare18 import here,front,board,old,replace
src17=front/'board17_general';regular=front/'regular17'
def table():
    s=(src17/'reciprocal_tables.cpp').read_text().replace('[16]','[17]').replace('<16;','<17;').replace('used>>16','used>>17')
    s=replace(s,'if(d>18)break;','if(d>14)break;')
    s=replace(s,'ifstream in("all_links.txt");',f'ifstream in("{board}/all_links.txt");')
    file=here/'reciprocal_table18.cpp';file.write_text(s)
    subprocess.run(['g++','-O3','-std=c++20',str(file),'-o',str(here/'reciprocal_table18')],check=True)
    subprocess.run([str(here/'reciprocal_table18')],cwd=here,check=True)
def edge():
    s=(src17/'edge_score_tables.cpp').read_text().replace('V=17','V=18').replace('used>>16','used>>17').replace('min(16,','min(17,').replace('if(d>18)continue;','if(d>14)continue;')
    s=replace(s,'#include "../../frontier20261120_push/next/third_star.hpp"',f'#include "{old}/third_star.hpp"')
    s=replace(s,'ifstream in("all_links.txt");',f'ifstream in("{board}/all_links.txt");')
    file=here/'edge_table18.cpp';file.write_text(s)
    subprocess.run(['g++','-O3','-std=c++20',str(file),'-o',str(here/'edge_table18')],check=True)
    subprocess.run([str(here/'edge_table18')],cwd=here,check=True)
def cpp(partner=11):
    a=(regular/'coflag.hpp').read_text();a=replace(a,'sites=16','sites=17');(here/'coflag18.hpp').write_text(a)
    b=(src17/'reciprocal.hpp').read_text().replace('[16]','[17]').replace('<16;','<17;').replace('1<<16,false','1<<17,false')
    b=replace(b,'#include "../regular17/coflag.hpp"','#include "coflag18.hpp"')
    b=replace(b,'std::string file="reciprocal_"',f'std::string file="{here}/reciprocal_"')
    b=replace(b,'file="extended_tables/"+file;','');(here/'reciprocal18.hpp').write_text(b)
    e=(src17/'edge_scores.hpp').read_text();e=replace(e,'"edge_scores.txt"',f'"{here}/edge_scores.txt"');(here/'edge18.hpp').write_text(e)
    s=(here/'literal18.cpp').read_text().replace('#include "../../frontier20261127/board17_general/reciprocal.hpp"','#include "reciprocal18.hpp"').replace('#include "../../frontier20261127/board17_general/edge_scores.hpp"','#include "edge18.hpp"')
    file=here/'reciprocal_board18.cpp';file.write_text(s)
    flags='BOARD_SIZE=18 EXACT_TAIL ROOT_ORBITS SELECT_LABELS THIRD_STAR UNIVERSAL_FLAGS PARTIAL_PRICES SECOND_ORBITS FAST_CAPACITY RELAX_LAST_DP DONOR_SELECTION FAST_COLORS FAST_SIGNATURES ROLE_PRICES NEW_EDGE_CEILINGS COMPACT_ORBITS MATE_CORE FAST_TAIL_COUNTS DYNAMIC_TAIL PARTNER11 LOCAL_SHORE12 ALL_TWELVE_CLOSED TRACK_SHORE_PRICES SEGMENT_JOURNAL GENERAL_RECIPROCAL RECIPROCAL_PRICES ROOT_EDGE_SCORES SECOND_EDGE_SCORES'.split()
    flags=[f'PARTNER{partner}' if f=='PARTNER11' else f for f in flags]
    subprocess.run(['g++','-O3','-std=c++20','-march=native','-I'+str(board),'-I'+str(old),*['-D'+f for f in flags],str(file),'-o',str(here/('reciprocal18' if partner==11 else 'reciprocal12'))],check=True)
if __name__=='__main__':
    for mode in sys.argv[1:]:{'table':table,'edge':edge,'cpp':cpp,'cpp12':lambda:cpp(12)}[mode]()
