"""Reverse the literal label traversal and residual order and use the second input source."""
from prepare_board import here,old,replace
import subprocess
s=(here/'root17board.cpp').read_text()
s=replace(s,str(here/'exact.txt'),str(here/'exact_second.txt'))
s=replace(s,str(here/'role.txt'),str(here/'role_second.txt'))
file=here/'check17board.cpp';file.write_text(s)
flags='BOARD_SIZE=17 EXACT_TAIL ROOT_ORBITS SELECT_LABELS THIRD_STAR UNIVERSAL_FLAGS PARTIAL_PRICES SECOND_ORBITS FAST_CAPACITY DONOR_SELECTION FAST_COLORS FAST_SIGNATURES ROLE_PRICES NEW_EDGE_CEILINGS COMPACT_ORBITS MATE_CORE FAST_TAIL_COUNTS DYNAMIC_TAIL PARTNER12 GENERAL_RECIPROCAL RECIPROCAL_PRICES ROOT_EDGE_SCORES SECOND_EDGE_SCORES LOCAL_SHORE12 ALL_TWELVE_CLOSED TRACK_SHORE_PRICES SEGMENT_JOURNAL ALT_ORDER'.split()
subprocess.run(['g++','-O3','-std=c++20','-march=native','-I'+str(old),*['-D'+f for f in flags],str(file),'-o',str(here/'check17board')],check=True)
src=(here/'search.py').read_text().replace("'root17board'","'check17board'").replace("'exact.txt'","'exact_second.txt'").replace("'role.txt'","'role_second.txt'").replace("f'17sites_55_", "f'replay17sites_55_")
(here/'replay_search.py').write_text(src)
