"""Keep complete labelled neighbor words consistent with each of the nine residual spectra."""
from pathlib import Path
from collections import Counter,defaultdict
p=Path(__file__).resolve().parent;six=p.parent/'sixteen';base=p.parents[1]/'frontier20261120_push/next';high={}
for l in (six/'rooted_star_tokens.txt').open():
 _,d,w=map(int,l.split()[:3]);high[d]=max(high.get(d,0),w)
allwords={};bycase=defaultdict(list);hs=[]
for line in (six/'seven_tail_32.txt').open():
 t,sites=line.split('|');hs.append((list(map(int,t.split())),list(map(int,sites.split()))))
ids=list(map(int,(p/'low_lift16_wanted.txt').read_text().split()));cube=Counter()
for l in (p/'seven_words16.txt').open():
 a=list(map(int,l.split()));link,root,site,u,span=a[:5];j=5;dg=[];ws=[]
 for i in range(span):
  dg.append(a[j]);j+=1;k=a.index(0,j);w=tuple(a[j:k]);assert w;ws.append(w);j=k+1
 assert j==len(a)-1 and 0<=u<span and dg[u]==16 and root==32;mc=Counter(dg);mc[7]+=1
 for case in ids:
  H,sites=hs[case]
  if site!=sites[0]or any(n>H[k-7]for k,n in mc.items()):continue
  if a[-1]+sum((n-mc[d+7])*high.get(d+7,0)for d,n in enumerate(H))<12228:continue
  for w in ws:
   if w not in allwords:allwords[w]=len(allwords)+1
  bycase[case].append((link,u,*(allwords[w]for w in ws)));cube[case,link,u]+=1
with (p/'word16_dictionary.txt').open('w')as fp:
 for w,n in allwords.items():print(n,len(w),*w,file=fp)
with (p/'word16_cases.txt').open('w')as fp:
 for k,rows in bycase.items():
  for row in sorted(set(rows)):print(k,*row,file=fp)
for case in ids:print(case,'witness words',len(bycase[case]),'types and high coordinates',{(l,u):n for (i,l,u),n in cube.items()if i==case})
print('total distinct reciprocal words',len(allwords))
