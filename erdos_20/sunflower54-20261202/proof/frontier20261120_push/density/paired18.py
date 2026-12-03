"""Finite arithmetic for forced 20/16+ and 20/17+ edges on support eighteen."""
for cut,want in [(15,504),(16,515)]:
    best=0
    for h in range(1,21):
        for l in range(20,58-h):
            b=57-h-l
            if cut*l<20*h:continue
            total_b=min(19*b,(20-h)*b+cut*l-20*h)
            if total_b<(cut+1)*b:continue
            best=max(best,20*h+cut*l+total_b)
    print('low degree',cut,'maximum degree sum',best,'maximum edges',best//2)
    assert best//2==want
