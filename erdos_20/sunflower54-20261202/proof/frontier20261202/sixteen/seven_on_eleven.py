"""Root the 55-row problem at a degree-six/seven point with a unique degree-sixteen point."""
from pathlib import Path
import sys
from coverage import here,q
src=q/'low4'/'reciprocal_small.py'
code=src.read_text().replace('        if h==59 and sum(U', '''        others=sorted(d for d in ds if d!=small)
        if len(others)!=3 or others[0]<14 or others[-1]>15 or others.count(14)>1:continue
        if h==59 and sum(U''')
code=code.replace("pair_floor = n -(37 if h<=60 and (n==56 or m<=15) else 38)","pair_floor = 19").replace("        if h==59 and sum(U", "        if g>19:continue\n        if h==59 and sum(U")
pos=code.index('    donors=set();shapes=[]')
end=code.index('    from functools import lru_cache',pos)
part=code[pos:end].replace('    for l in','    major_count=-1\n    for l in').replace('        if degree==small:', '''        if degree==16:
            major_count+=1
            if major_count not in (11,17,19,20,21,23,24,31,32,33,34,35):continue
        if degree==small:''')
code=code[:pos]+part+code[end:]
pos=code.index('        rawgood.append(idx);states={()}')
end=code.index('    print(\'members\'',pos)
code=code[:pos]+'''        if max(K).bit_length()>11:continue
        rawgood.append(idx)
        available=sorted(tables,key=len);cache=set()
        span=len(multiplicity);nfree=17-span
        def dfs(step,state):
            nonlocal visits
            key=(step,state)
            if key in cache:return False
            cache.add(key)
            if step==len(available):
                degrees=[d for _,d,w in state]
                if set(degrees)<={14,15} and degrees.count(14)<=1:
                    inventory[idx,tuple(sorted(degrees))]+=1
                    return True
                return False
            used={v:(degree,ports) for v,degree,ports in state}
            for choice in available[step]:
                visits+=1;temp=used.copy()
                for v,t,c in choice:
                    before,parts=temp.get(v,(D[t],()));word=tuple(sorted((*parts,(t,c))))
                    if before!=D[t] or not starts(D[t],multiplicity[v],word):break
                    temp[v]=(D[t],word)
                else:
                    if sum(d==14 for d,_ in temp.values())<=1 and dfs(step+1,tuple(sorted((v,d,w) for v,(d,w) in temp.items()))):return True
            return False
        if dfs(0,()):live.append(idx)
'''+code[end:]
space={'__name__':'substar_low','__file__':str(src)};exec(compile(code,str(src),'exec'),space)
for deg in map(int,sys.argv[1:]):space['run'](55,16,deg,59 if deg==6 else 60,0)
