"""Test a Tutte obstruction by ordered enumeration of component sizes with a deficit budget."""
from functools import cache
import sys

def test(erased,matched,budget,minimum,n=56):
    for barrier in range(19):
        vertices=n-erased-barrier
        options=[]
        for r in range(1,vertices+1):
            for a in range(1,min(20,r)+1):
                # Allow disconnected or over-large component types here: an enlarged domain.
                inner=min(r*(r-1)//2,(r*a)//2,(r*r)//4)
                outgoing=(barrier+erased-2*matched)*a+matched*min(r,2*a)
                total=2*inner+outgoing
                if total>=minimum*r and max(0,20*r-total)<=budget:
                    options.append((r,a,max(0,20*r-total)))
        @cache
        def possible(start,left,ind,loss,needed):
            if left==0:return needed<=0
            if max(1,needed)>ind or left<max(1,needed):return False
            for i in range(start,len(options)):
                size,alpha,cost=options[i]
                if size>left:break
                if alpha<=ind and cost<=loss and possible(i,left-size,ind-alpha,loss-cost,needed-size%2):
                    return True
            return False
        if possible(0,vertices,20,budget,barrier+2+(n-erased)%2):
            print('permitted barrier',erased,matched,budget,minimum,barrier,flush=True)
            return
    print('all barriers excluded',erased,matched,budget,minimum,flush=True)

if __name__=='__main__':
    for arg in sys.argv[1:]:
        test(*map(int,arg.split(',')))
