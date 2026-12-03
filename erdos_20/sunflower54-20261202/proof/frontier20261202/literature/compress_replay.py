"""Store large unrestricted independent traversals without retaining their plain text."""
import gzip,hashlib,pathlib,subprocess,sys
original,*args=sys.argv[1:]
degree=int(args[1]);output=pathlib.Path(__file__).resolve().parent/f'twenty_full{degree}.log.gz'
digest=hashlib.sha256();records=0;last=b''
with subprocess.Popen([original,*args],stdout=subprocess.PIPE) as run:
 with gzip.open(output,'wb',compresslevel=1) as zipfile:
  while block:=run.stdout.read(1<<20):
   zipfile.write(block);digest.update(block);records+=block.count(b'\n');last=(last+block)[-512:]
 assert run.wait()==0
footer=last.splitlines()[-1].decode();assert footer.startswith(f'degree {degree} roots ')
print('Complete unrestricted traversal compressed in',output.name,'uncompressed sha256',digest.hexdigest(),'lines',records,flush=True)
print(footer,flush=True)
