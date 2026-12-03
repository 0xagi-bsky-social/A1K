# Joint root/star constraints for one private row and one nonprivate mate.
from collections import Counter
import numpy as np
from twin_transport import coords,code,triple_data

def matrix(centers,allowed,external,single,shore,ordinary=23,sole16=True):
    mat,loss,W,marked,ports=external
    marg=[];cell_sizes={7:2}
    eligibility=np.ones(len(mat),dtype=bool)
    for j,(d,w,vals) in enumerate(centers):
        freq=Counter(vals);freq[(0,)*len(vals[0])]+=ordinary-len(vals)
        assert sum(freq.values())==ordinary
        marg.append(freq)
        for pos,g in enumerate(coords[j]):
            total=sum(c*t[pos] for t,c in freq.items())
            assert total%(4-g.bit_count())==0
            count=total//(4-g.bit_count())
            assert g not in cell_sizes or cell_sizes[g]==count
            cell_sizes[g]=count
        codes=[code(v) for v in freq]
        eligibility &= np.isin(ports[j],codes)
    cell_sizes[0]=55-sum(cell_sizes.values())
    size=np.array([cell_sizes[i] for i in range(8)])
    assert 0<=size[0]<=20
    eligibility&=(mat<=size[:7]).all(axis=1)&(loss<=allowed)
    if max(c[0] for c in centers)>=16:eligibility&=(mat.sum(axis=1)+single)<=(15 if sole16 else 16)
    if shore is not None and size[0]>=19:eligibility&=mat[:,0]<=11
    isel=np.flatnonzero(eligibility)
    if not len(isel):return None
    h=mat[isel];cols=[];rhs=[]
    for j,freq in enumerate(marg):
        for v,ct in sorted(freq.items()):
            if ct:
                cols.append(ports[j][isel]==code(v));rhs.append(ct)
    cols.append(h[:,0]);rhs.append(4*size[0])
    eq=len(cols);cweight=sum(v[1] for v in centers)
    cols.extend([loss[isel]//10**6,-W[isel],-marked[isel],(h.sum(axis=1)+single[isel])>=(16 if sole16 else 17)])
    rhs.extend([allowed//10**6,cweight+3-11940,cweight+3-216*(55-size[0]),1])
    if shore is not None:
        g=int(size[0]);p0=3*g*(g-1)
        cols.extend([shore[isel,0],-shore[isel,1],-shore[isel,2],-(h[:,0]*(h[:,0]-1)//2+h[:,0]**2//4)])
        rhs.extend([p0,-p0,-6*g*max(0,55-g-20),-g*(g-1)])
    # Outside each possible root-trace triple, at least one exterior point occurs exactly twice.
    # The two private points occur at most once apiece in any triple, so are never witnesses.
    h=np.c_[h,single[isel]]
    for groups,wanted in triple_data(size):
        co=[np.ones(len(h),dtype='int64'),np.zeros(len(h),dtype='int64'),np.zeros(len(h),dtype='int64')]
        for g,reps in groups.items():
            yes=h[:,g];no=size[g]-yes
            def choose(x,k):
                if k==0:return np.ones(len(h),dtype='int64')
                if k==1:return x
                if k==2:return x*(x-1)//2
                return x*(x-1)*(x-2)//6
            poly=[choose(yes,i)*choose(no,reps-i) for i in range(min(2,reps)+1)]
            co=[sum(co[j-i]*poly[i] for i in range(min(len(poly)-1,j)+1)) for j in range(3)]
        cols.append(-co[2]);rhs.append(-wanted)
    return np.array(cols,dtype='int64').T,np.array(rhs,dtype='int64'),eq

