"""Generate a complete sunflower SAT instance for a marked finite board on demand."""
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys,hashlib
from reduction import HERE,edges,inds,sunflower

class CNF:
    def __init__(self,n):
        import tempfile
        self.n=n;self.clauses=0
        self.body=tempfile.TemporaryFile(mode='w+b')
    def add(self,*lits):
        # Python booleans are constant boundary cases, never DIMACS variables.
        if any(z is True for z in lits):return
        xs=[v for v in lits if v is not False]
        self.body.write((' '.join(map(str,xs))+' 0\n').encode())
        self.clauses+=1
    def fresh(self):self.n+=1;return self.n
    def interval(self,variables,lo,hi):
        if lo>hi or hi<0 or lo>len(variables):self.add();return
        if lo<=0 and hi>=len(variables):return
        if hi==0:
            for x in variables:self.add(-x)
            return
        # s_ij says at least j of the first i variables are set.
        prev={0:True};m=min(len(variables),hi+1)
        if hi>=len(variables):m=lo
        def neg(z):return not z if type(z)==bool else -z
        for i,x in enumerate(variables,1):
            cur={0:True}
            for j in range(1,min(i,m)+1):
                a=prev.get(j,False);b=prev.get(j-1,False);v=self.fresh()
                self.add(neg(a),v);self.add(-x,neg(b),v)
                self.add(-v,a,x);self.add(-v,a,b);cur[j]=v
            prev=cur
        if lo>0:self.add(prev[lo])
        if hi<len(variables):self.add(-prev[hi+1])
    def write(self,p):
        import shutil
        with p.open('wb') as out:
            out.write(f'p cnf {self.n} {self.clauses}\n'.encode());self.body.seek(0);shutil.copyfileobj(self.body,out)
        self.body.close()

def overlap_cuts(cnf,core,pool,min_edges=36,min_matching=16):
    # A selected triple label with two incident rows represents exactly one
    # edge of the overlap graph, since no three members may contain the triple.
    from collections import defaultdict
    fixed=defaultdict(int);outsiders=defaultdict(list)
    def triples(row):return [row^(1<<j) for j in inds(row)]
    for row in core:
        for t in triples(row):fixed[t]+=1
    for v,row in enumerate(pool,1):
        for t in triples(row):outsiders[t].append(v)
    active={};matching={}
    for t in sorted(fixed.keys()|outsiders.keys()):
        q=fixed[t];vs=outsiders[t]
        if len(vs)+q<2:continue
        e=active[t]=cnf.fresh();m=matching[t]=cnf.fresh();cnf.add(-m,e)
        if q==1:cnf.add(-e,*vs)
        elif q==0:
            for j in range(len(vs)):cnf.add(-e,*vs[:j],*vs[j+1:])
    for v,row in enumerate([*core,*pool]):
        prefix=[] if v<len(core) else [-(v-len(core)+1)]
        for a,b in combinations([matching[t] for t in triples(row) if t in matching],2):
            cnf.add(*prefix,-a,-b)
    cnf.interval(list(active.values()),min_edges,len(active))
    cnf.interval(list(matching.values()),min_matching,len(matching))

def generate(h,path,full=True,overlap=False):
    k=len(h);ps=list(edges(h));p=[x for x,t in ps];D=[t for x,t in ps];m=len(p)
    cnf=CNF(m);cnf.interval(list(range(1,m+1)),57-k,57-k)
    for q in range(19):
        vs=[j+1 for j,x in enumerate(p) if x>>q&1]
        cnf.interval(vs,0,16-sum(x>>q&1 for x in h))
    for i,r in enumerate(h):
        nonmeet=[j+1 for j,x in enumerate(p) if not x&r]
        n0=sum(not(x&r) for x in h);cnf.interval(nonmeet,13-n0,20-n0)
        priv=[j+1 for j,t in enumerate(D) if t==1<<i]
        nei=[j+1 for j,t in enumerate(D) if t>>i&1]
        cnf.interval(priv,0,8);cnf.interval(nei,0,19)
    # adj[i] is the set of larger positions compatible with i and all fixed rows.
    adj=[0]*m
    for i,(x,t) in enumerate(ps):
        for j in range(i+1,m):
            y,u=ps[j];a=x&y;b=x|y
            if (t==u and t.bit_count()==1 and a.bit_count()<=1) or any(z&b==a for z in h):
                cnf.add(-1-i,-1-j)
            else:adj[i]|=1<<j
    if full:
        colon=[sum(1<<j for j,x in enumerate(p) if x>>t&1) for t in range(19)]
        all_=(1<<m)-1
        for i,x in enumerate(p):
            for j in inds(adj[i]):
                y=p[j];same=x&y;different=x^y
                left=adj[i]&adj[j]
                for t in inds(same):left &= colon[t]
                for t in inds(different):left &= all_^colon[t]
                for z in inds(left):cnf.add(-1-i,-1-j,-1-z)
    if overlap:overlap_cuts(cnf,h,p)
    cnf.write(path)
    return p,cnf.n,cnf.clauses

def run(solver,k,i,budget,full,overlap=False):
    from time import monotonic
    ds=json.loads((HERE/'boards.json').read_text());h=ds[str(k)][i]['core'];start=monotonic()
    with TemporaryDirectory() as folder:
        path=Path(folder)/'instance.cnf';p,n,m=generate(h,path,full,overlap)
        with path.open('rb') as r:sha=hashlib.file_digest(r,'sha256').hexdigest()
        model=subprocess.run([solver,'-q','-t',str(budget),str(path)],capture_output=True,text=True)
        lines=model.stdout.splitlines()
        status='bounded' if model.returncode==0 and 's UNKNOWN' in lines else 'unsat' if model.returncode==20 else 'sat' if model.returncode==10 else 'interrupted'
        result={'size':k,'type':i,'outside':len(p),'full_sunflower_clauses':full,'variables':n,'clauses':m,
                'sha256':sha,'seconds_limit':budget,'exit':model.returncode,'status':status,'elapsed':round(monotonic()-start,2)}
        if overlap:result['overlap_constraints']={'pairs_at_least':36,'matching_at_least':16}
        if status=='sat':
            true={int(v) for l in lines if l.startswith('v ') for v in l[2:].split() if int(v)>0}
            F=h+[r for j,r in enumerate(p,1) if j in true]
            valid=len(F)==57 and all(not sunflower(*z) for z in combinations(F,3))
            result['verified_family']=F if valid else None
            if full:assert valid
        if status=='unsat':
            # Hold a solver-only outcome as discovery pending exact proof replay.
            result['certificate_verified']=False
        print(json.dumps(result),flush=True)
def controls(solver):
    with TemporaryDirectory() as tmp:
        p=Path(tmp)/'t.cnf';cnt=0
        for d in range(5):
            for lo in range(d+1):
                for hi in range(lo,d+1):
                    for x in range(1<<d):
                        c=CNF(d);c.interval(list(range(1,d+1)),lo,hi)
                        for j in range(d):c.add(j+1 if x>>j&1 else -(j+1))
                        c.write(p);ret=subprocess.run([solver,'-q',str(p)],capture_output=True).returncode
                        assert ret==(10 if lo<=x.bit_count()<=hi else 20);cnt+=1
        print('all fixed-assignment cardinality controls',cnt,flush=True)
if __name__=='__main__':
    solver=sys.argv[1]
    if sys.argv[2]=='control':controls(solver)
    else:
        for arg in sys.argv[4:]:
            k,i=map(int,arg.split('/'));run(solver,k,i,int(sys.argv[3]),sys.argv[2] in ('full','overlap'),sys.argv[2]=='overlap')
