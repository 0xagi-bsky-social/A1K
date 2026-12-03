"""Fresh-build every finite oracle for a closed global fifteen-link branch."""
from pathlib import Path
import filecmp,json,subprocess,sys,tempfile
import global15,hub15_direct,hub15_price,hub15_attach,hub15_external,hub15_terminal
from onehole import verify_shapes
H=Path(__file__).resolve().parent
def replay(c):
 verify_shapes()
 with tempfile.TemporaryDirectory() as tmp:
  tmp=Path(tmp);bins={}
  for name in ('local15','hub15_fast','hub15_outside'):
   bins[name]=str(tmp/name)
   subprocess.run(['c++','-std=c++20','-O3',str(H/(name+'.cpp')),'-o',bins[name]],check=True)
  stars=(H.parent/'stars/eligible_15.txt').read_text().splitlines()
  selection=''.join(str(x)+' '+stars[x]+'\n' for x in [24,29])
  table=tmp/'table.txt'
  with table.open('w') as f:subprocess.run([bins['local15'],str(H.parent/'stars/tokens_18.txt')],input=selection,text=True,stdout=f,check=True)
  assert filecmp.cmp(table,H/'local15-exterior-table.txt',shallow=False)
  print('Checked fifteen fixed rows in both models against all four-corner tokens.',flush=True)
  hub15_direct.direct(c)
  global15.main(c,18,True,True)
  hub15_price.price(c,0,True)
  initial=json.loads((H/f'hub15-prices-{c}-0.json').read_text())
  previous={i for i,(v,cer) in enumerate(initial) if v>=57}
  cs=hub15_attach.choose(c,bins['hub15_fast'])
  assert json.loads(json.dumps(cs))==json.loads((H/f'hub15-attached-{c}.json').read_text()) and {j for j,h,g in cs}==previous
  print('Checked full point-link attachments for',len(cs),'remaining profiles.',flush=True)
  hub15_external.test(c,bins['hub15_outside'],True)
  hub15_terminal.run_term(c,True)
  raw=json.loads((H/f'hub15-terminal-{c}.json').read_text())
  assert all(v<57 for j,k,v,cer in raw)
  vals=[list(map(int,l.split())) for l in (H.parent/'stars/eligible_16.txt').read_text().splitlines()]
  localmax=lambda f:max(sum(bool(a&b) for a in f) for b in f)
  assert len(vals)==9 and all(localmax(f)<=9 for f in vals[:-1]) and localmax(list(map(int,stars[c].split())))>9
  print('CLOSED global fifteen-link template',c,'with',len(raw),'final integral checks.',flush=True)
if __name__=='__main__':replay(int(sys.argv[1]))
