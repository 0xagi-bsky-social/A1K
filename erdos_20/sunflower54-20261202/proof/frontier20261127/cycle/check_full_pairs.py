"""Independently rule out an inadequately large matching on the full rows."""
from functools import cache

def check(budget,goal):
    tested=0
    for full in range(57-budget,56):
        low=56-full
        for s in range(21):
            # Failure of a matching of size goal leaves >= full-2(goal-1) unmatched.
            odd=full-2*(goal-1)+s
            if odd>20 or odd>full-s:continue
            tested+=1
            @cache
            def barrier(vertices,min_size,alpha,missing_odd,cut_supply):
                if not vertices:return missing_odd<=0
                if missing_odd>alpha or missing_odd>vertices:return False
                for r in range(min_size,vertices+1):
                    for a in range(1,min(r,alpha)+1):
                        # Connectedness is not required in this overestimate.
                        # The neighbor/nonneighbor Ramsey recurrence gives
                        # R(3,a+1) <= (a+1)(a+2)/2, including a=1.
                        if 2*r>=(a+1)*(a+2):continue
                        e=min(r*(r-1)//2,r*a//2,(r*r)//4)
                        q=max(0,r*20-2*e)
                        if q>cut_supply or q>(low+s)*a:continue
                        if barrier(vertices-r,r,alpha-a,missing_odd-r%2,cut_supply-q):
                            return True
                return False
            assert not barrier(full-s,1,20,odd,19*low-1+20*s),(budget,goal,full,s)
            barrier.cache_clear()
    print('deficit at most',budget,'guaranteed full-row pairs',goal,
          'nontrivial Tutte parameter tests',tested,flush=True)

if __name__=='__main__':
    for d,m in ((32,5),(26,10),(20,15),(14,21)):check(d,m)
