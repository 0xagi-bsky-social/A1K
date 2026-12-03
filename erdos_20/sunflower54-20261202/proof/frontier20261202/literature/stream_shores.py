"""Feed complete newline-terminated records of an actively growing root traversal."""
import pathlib,subprocess,sys,time
source,tool,dest=sys.argv[1:4]
marker=(sys.argv[4].encode()+b" ") if len(sys.argv)>4 else b"degree "
with open(source,'rb') as f,open(dest,'wb') as output:
 with subprocess.Popen([tool,'/dev/stdin','gate'],stdin=subprocess.PIPE,stdout=output) as proc:
  while True:
   pos=f.tell();data=f.read(1024*1024);i=data.rfind(b'\n')
   if i<0:
    f.seek(pos);time.sleep(1);continue
   lines=data[:i+1];f.seek(pos+i+1);proc.stdin.write(lines)
   if lines.startswith(marker) or b'\n'+marker in lines:break
  proc.stdin.close();assert proc.wait()==0
