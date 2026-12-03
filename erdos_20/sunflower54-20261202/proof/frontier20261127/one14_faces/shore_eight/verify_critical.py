"""Independently reconstruct the integral inequalities of the final trace cases."""
from verify_trace_prices import *
def replay(path):
 data=json.loads(path.read_text());d,q,scale=data['d'],data['q'],data['scale']
 base=json.loads((here/f'global_trace{q}.json').read_text())
 old=next((n,b) for dd,n,b,_ in base['orbits'] if dd==d);assert old[0]==data['orbit'] and old[1]>=55
 D={i for i in range(20) if d>>i&1};K=[h for i,h in enumerate(H) if i not in D];n=len(K);assert len(D)==q
 cap={t:max_count[len(sets[t])]-sum(sets[t]<=h for h in K) for t in T}
 opts=[t for t in T if all(cap[x]>0 for x in cover[t]) and all(D&e for e in flowers[t])]
 atoms=[sets[t] for t in opts];hosts=K+atoms
 pt=[min(cap[x] for x in cover[t]) for t in opts];us={}
 for outer,upper,w in data['cases']:
  assert outer not in us and 0<=outer<=20;vsum=0;prices=[0]*len(opts)
  for key,v in w:
   assert isinstance(v,int) and v>=0;inp=[0]*len(opts);ex=0
   if key[0]=='subset':
    x=key[1];rhs=cap[x];inp=[int(sets[x]<=t) for t in atoms]
   elif key[0]=='disjoint':
    h=sets[key[1]];assert h in K;rhs=20;ex=1;inp=[int(not h&t) for t in atoms]
   elif key[0]=='interior':
    assert outer>0;rhs=20-n;inp=[int(len(t)==4) for t in atoms]
   elif key[0]=='rowtrace':
    h=sets[key[1]];t=sets[key[2]];assert h in K and t<h and t
    rhs={1:10,2:3,3:1}[len(t)]-sum(x&h==t for x in K);inp=[int(x&h==t) for x in atoms]
   elif key[0]=='point17':
    x=sets[key[1]];assert len(x)==1;rhs=17-sum(x<=h for h in K);inp=[int(x<=t) for t in atoms]
   elif key[0] in ('center16','densetwelve'):
    h=sets[key[1]];x=sets[key[2]];assert h in K and len(x)==1 and not x&h
    if key[0]=='center16':rhs=16;inp=[int(not h&t and x<=t) for t in atoms]
    else:rhs=122;ex=5;inp=[(5+2*int(x<=t)) if not h&t else 0 for t in atoms]
   elif key[0]=='clique':
    m=key[1];inds=[i for i in range(m.bit_length()) if m>>i&1];assert all(i<len(hosts) for i in inds)
    assert all(hosts[i]&hosts[j] for i,j in combinations(inds,2));rhs=20-sum(i<n for i in inds);inp=[(m>>(i+n))&1 for i in range(len(opts))]
   else:
    i,j=key[1:];x,y=atoms[i],atoms[j]
    assert any(h&x==h&y==x&y for h in K)
    if key[0]=='conflict':
     assert len(x)==4 or len(y)==4
     inp[i],inp[j]=pt[j],pt[i];rhs=pt[i]*pt[j]
    else:
     assert key[0]=='tripleconflict' and len(x)==len(y)==3;rhs=2;inp[i]=inp[j]=1
   rhs-=outer*ex;assert rhs>=0
   vsum+=v*rhs;prices=[a+v*b for a,b in zip(prices,inp)]
  assert all(a>=scale for a in prices)
  assert upper==n+outer+vsum//scale;us[outer]=upper
 assert sorted(us)==list(range(21))
 print(q,d,len(us),'upper',max(us.values()),'open',sum(v>=55 for v in us.values()),flush=True)
def all_cases(q):
 global_data=json.loads((here/f'global_trace{q}.json').read_text());s=0;pending=[]
 for d,n,b,_ in global_data['orbits']:
  if b<55:s+=n;continue
  f=here/f'critical{q}_{d}.json'
  ff=here/f'criticalplus{q}_{d}.json'
  if ff.exists():f=ff
  if f.exists():
   replay(f)
   if max(z[1] for z in json.loads(f.read_text())['cases'])<55:s+=n;continue
  pending.append((d,n))
 print('total',s,'/',comb(20,q),'pending',pending,flush=True)
if __name__=='__main__':
 for q in map(int,sys.argv[1:]):all_cases(q)
