from pathlib import Path
import subprocess
p=Path(__file__).resolve().parent
b=p.parents[1]/'frontier20261120_push/next'
g=p.parent/'board17_general'
h=(g/'reciprocal.hpp').read_text().replace('std::to_string(upper);','std::to_string(std::max(14,upper));').replace('if(d==D)w=', 'if(d>upper)continue;\n            if(d==D)w=')
assert h.count('if(d>upper)continue;')==1
(p/'reciprocal.hpp').write_text(h)
s=(b/'pair14.cpp').read_text();assert s.count('if(D>=19)ecap=16;')==1
s=s.replace('if(D>=19)ecap=16;','if(D!=14||N!=55)throw std::runtime_error("unique fourteen scope"); ecap=13;')
s=s.replace('#include "../../frontier20261127/board17_general/reciprocal.hpp"','#include "reciprocal.hpp"')
(p/'literal.cpp').write_text(s)
flags='BOARD_SIZE=17 EXACT_TAIL ROOT_ORBITS SELECT_LABELS THIRD_STAR UNIVERSAL_FLAGS PARTIAL_PRICES SECOND_ORBITS FAST_CAPACITY RELAX_LAST_DP DONOR_SELECTION FAST_COLORS FAST_SIGNATURES ROLE_PRICES NEW_EDGE_CEILINGS COMPACT_ORBITS MATE_CORE FAST_TAIL_COUNTS DYNAMIC_TAIL PARTNER12 GENERAL_RECIPROCAL RECIPROCAL_PRICES ROOT_EDGE_SCORES SECOND_EDGE_SCORES LOCAL_SHORE12 SEGMENT_JOURNAL ALL_TWELVE_CLOSED TRACK_SHORE_PRICES'.split()
subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(b),*['-D'+k for k in flags],p/'literal.cpp','-o','/tmp/sun_unique14_17_literal'],check=True)
