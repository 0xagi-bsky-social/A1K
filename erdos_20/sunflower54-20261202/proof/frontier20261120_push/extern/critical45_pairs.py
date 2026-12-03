from hull_price import *
i=45;folder=P/'cps_20_7_5';H,ds,_=json.loads((P/'fullcaps_20_7_5.json').read_text())[i];ts,cs=system(7,H,5,True)
for p,ub in enumerate(ds):cs.append(([j for j,u in enumerate(ts) if u>>p&1],ub-sum(h>>p&1 for h in H)))
tables=table_data(folder/'45.tables');d,cap,w,eta=json.loads((folder/'45.exact.json').read_text())
for j,g in w:
 ix,b=cs[j];cs.append(([a for a in range(len(ts)) if a not in ix],32-b+(cap-32*d)//g))
eds=[];slack=cap-32*d
for (I,A),coeff in zip(tables,eta):
 u=A@np.array(coeff,dtype=np.int64);peak=max(0,max(u));eds.append((I,A[u>=peak-slack]))
tables=eds
for lam in [0,1,2,4,8]:
 obj=[lam+(u.bit_count()==2) for u in ts];b,d,w,eta,k=solve_lp(len(ts),cs,tables,32*lam+18,obj)
 print(lam,b/d-32*lam,k,flush=True)
 if b<(32*lam+18)*d:
  (folder/'45_pairprice.json').write_text(json.dumps([lam,b,d,w,eta])+'\n');break
