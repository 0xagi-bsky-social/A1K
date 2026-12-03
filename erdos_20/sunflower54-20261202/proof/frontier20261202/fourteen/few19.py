from edge_upper import solve
from moment import profiles
for D in (112,110):
 for p in profiles(17):
    if p[-1]==5:
        print('fixed',D,p,flush=True);solve(5,2,D,p)
