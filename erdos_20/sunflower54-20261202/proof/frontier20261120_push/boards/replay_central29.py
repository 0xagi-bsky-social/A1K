"""Regenerate and reprice all finite stages for the central-deletion fifteen-link."""
from pathlib import Path
import filecmp,json,subprocess,tempfile
import global15,hub15_direct,hub15_price,hub15_join_price,central_hub,central_group,central_terminal
from onehole import verify_shapes
HERE=Path(__file__).resolve().parent
def main():
 verify_shapes()
 with tempfile.TemporaryDirectory() as scratch:
  dst=Path(scratch);bins={}
  for name in ('local15','hub15_fast','group_transport'):
   bins[name]=str(dst/name);subprocess.run(['c++','-O3','-std=c++20',str(HERE/(name+'.cpp')),'-o',bins[name]],check=True)
  stars=(HERE.parent/'stars/eligible_15.txt').read_text().splitlines();rows=''.join(str(c)+' '+stars[c]+'\n' for c in (24,29))
  with (dst/'table.txt').open('w') as out:subprocess.run([bins['local15'],str(HERE.parent/'stars/tokens_18.txt')],input=rows,text=True,stdout=out,check=True)
  assert filecmp.cmp(dst/'table.txt',HERE/'local15-exterior-table.txt',shallow=False);hub15_direct.direct(29)
  global15.main(29,18,True,True);hub15_price.price(29,0,True)
  hub15_join_price.runjoin(29,bins['hub15_fast'],True)
  central_hub.central(29,bins['hub15_fast'],True)
  prices=json.loads((HERE/'hub15-joint-prices-29.json').read_text());mid=json.loads((HERE/'central29-index.json').read_text())
  assert {a[0] for a in mid}=={r[0] for r in prices if r[-1]>=57}
  central_group.grouped(29,bins['group_transport'],True);central_terminal.finalprice(29,True)
  leaves=[json.loads(l) for l in (HERE/'central29-terminal.jsonl').read_text().splitlines()]
  assert all(v<57 for j,k,v,p in leaves)
  s16=[list(map(int,l.split())) for l in (HERE.parent/'stars/eligible_16.txt').read_text().splitlines()]
  mx=lambda z:max(sum(bool(a&b) for a in z) for b in z)
  assert len(s16)==9 and all(mx(it)<=9 for it in s16[:-1]) and mx(list(map(int,stars[29].split())))==12
  print('CLOSED global fifteen-link template 29 with',len(leaves),'final integral checks.',flush=True)
if __name__=='__main__':main()
