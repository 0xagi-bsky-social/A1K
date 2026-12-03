from row19 import trial,load_root
import sys
for i in (11,17,19,20,21,23,24,31,32,33,34,35):
 for cap,co in ((15,1),(11,5),(12,4),(13,4)):
    r=trial(i,cap,True,co,force_high=4)
    if len(r)==3: print(i,cap,co,'domains',sum(map(len,r[0])),sum(map(len,r[1])),flush=True)
    else:print(i,cap,co,'excluded',r,flush=True)
 load_root.cache_clear()
