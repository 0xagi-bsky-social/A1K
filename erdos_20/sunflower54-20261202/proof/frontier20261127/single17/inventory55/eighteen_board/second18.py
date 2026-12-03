"""Independent catalogue and reversed extension traversal without the literal eight-cell cut."""
from prepare18 import here,board,old,replace
import subprocess
s=(here/'root18board.cpp').read_text().replace('#include "../../frontier20261127/board17_general/reciprocal.hpp"','#include "reciprocal18.hpp"').replace('#include "../../frontier20261127/board17_general/edge_scores.hpp"','#include "edge18.hpp"')
s=replace(s,str(here/'exact.txt'),str(here/'exact_second.txt'));s=replace(s,str(here/'role.txt'),str(here/'role_second.txt'))
file=here/'check18.cpp';file.write_text(s)
flags='BOARD_SIZE=18 EXACT_TAIL ROOT_ORBITS SELECT_LABELS THIRD_STAR UNIVERSAL_FLAGS PARTIAL_PRICES SECOND_ORBITS FAST_CAPACITY DONOR_SELECTION FAST_COLORS FAST_SIGNATURES ROLE_PRICES NEW_EDGE_CEILINGS COMPACT_ORBITS MATE_CORE FAST_TAIL_COUNTS DYNAMIC_TAIL PARTNER12 LOCAL_SHORE12 ALL_TWELVE_CLOSED TRACK_SHORE_PRICES SEGMENT_JOURNAL GENERAL_RECIPROCAL RECIPROCAL_PRICES ROOT_EDGE_SCORES SECOND_EDGE_SCORES ALT_ORDER'.split()
subprocess.run(['g++','-O3','-std=c++20','-march=native','-I'+str(board),'-I'+str(old),*['-D'+x for x in flags],str(file),'-o',str(here/'check12')],check=True)
s=(here/'search18.py').read_text().replace("flag=target!='root18board'","flag=False").replace("('reciprocal','mirror')","('reciprocal','mirror','check')").replace("here/'exact.txt'","here/'exact_second.txt'").replace("here/'role.txt'","here/'role_second.txt'")
(here/'repeat18.py').write_text(s)
