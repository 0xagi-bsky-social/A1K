"""Support bounds by high-site and private-site counts, recosted integrally."""
from project_support import build,Q,create,destroy,load,log,solve,optimal,dual,D,I,POINTER
from scipy.sparse import csc_matrix
import numpy as np,json,sys

def run(cap,cut,mode):
    (starts,ix,val,ub,obj),rhs,eq,nrows=build(55,cap,cut,7)
    rhs[-3]=-11940
    mat=csc_matrix((val,ix,starts),shape=(len(rhs),len(obj)),dtype='int64')
    private=int(np.flatnonzero(np.asarray(mat[-6,:].toarray()).ravel())[0]);assert mat[0,private]==1
    for maxprivate in (0,1,2):
        b=rhs.copy();b[-6]=maxprivate;u=ub.copy();u[private]=maxprivate
        dest=Q/f'sector55_{cap}_{cut}_{maxprivate}.json'
        if mode=='solve':
            model=create()
            try:
                lb=b.astype(float);lb[eq:]=-1e50
                buffers=(starts,ix,val.astype(float),np.zeros(len(u)),u.astype(float),-obj.astype(float),lb,b.astype(float))
                log(model,0);load(model,len(u),len(b),*[a.ctypes.data_as(POINTER(I if j<2 else D)) for j,a in enumerate(buffers)])
                code=solve(model,0)
                if not optimal(model):print("discovery returned",code,"checking candidate with full integer recost",flush=True)
                a=dual(model);scale=10**9;y=np.array([round(-a[i]*scale) if i<eq else max(0,round(-a[i]*scale)) for i in range(len(b))],dtype='int64')
            finally:destroy(model)
        else:
            scale,terms,prev=json.loads(dest.read_text());y=np.zeros(len(b),dtype='int64')
            for i,v in terms:y[i]=v
        assert min(y[eq:])>=0 and int(np.max(abs(y)))*int(abs(mat).sum(axis=0).max())<2**62
        loss=np.maximum(0,scale*obj.astype('int64')-mat.T@y);score=sum(int(p)*int(v) for p,v in zip(y,b))+sum(int(u[i])*int(loss[i]) for i in np.flatnonzero(loss))
        if mode=='solve':dest.write_text(json.dumps([scale,[(int(i),int(y[i])) for i in np.flatnonzero(y)],score],separators=(',',':'))+'\n')
        else:assert score==prev
        print('cap',cap,'at most one site of degree >=',cut,'private <=',maxprivate,'support <=',score,'/',scale,'floor',score//scale,flush=True)
if __name__=='__main__':
    for p in sys.argv[2:]:run(*map(int,p.split(',')),sys.argv[1])
