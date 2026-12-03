"""Integral arithmetic for disjointness graphs with no 20/high edge."""
for cut in (15,16,17):
    records=[]
    for h in range(1,21):
        for l in range(20,58-h):
            b=57-h-l
            if l<=21 and h>=6:continue
            if cut*l<20*h:continue
            total_b=min(19*b,(20-h)*b+cut*l-20*h)
            if total_b<(cut+1)*b:continue
            records.append(((20*h+cut*l+total_b)//2,h,l,b))
    best=max(x[0] for x in records);arg=[x for x in records if x[0]==best]
    print(cut,best,arg)
    if cut==17:assert arg==[(524,5,20,32)]
