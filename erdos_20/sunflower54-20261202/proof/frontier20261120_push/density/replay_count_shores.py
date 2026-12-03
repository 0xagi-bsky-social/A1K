"""Integer replay of complete split shores followed by the elementary ambient counts."""
from pathlib import Path
import re,subprocess,sys,tempfile
from twenty_ambient import ROOT
from shore_roots import produce
def main(level,stem,mode):
    rootstr=''.join(' '.join(map(str,t))+'\n' for t in produce())
    assert rootstr==(ROOT/'shore_roots.txt').read_text()
    with tempfile.TemporaryDirectory(prefix='sf_twenty_count_') as tmp:
        tmp=Path(tmp);exe=tmp/'enum';out=tmp/'out'
        subprocess.run(['g++','-std=c++20','-O3',str(ROOT/'split_twenty.cpp'),'-o',str(exe)],check=True)
        args=[str(exe),str(ROOT),str(level),'split',str(out)]+(['compress'] if mode=='reduced' else [])
        r=subprocess.run(args,check=True,capture_output=True,text=True)
        rec=r.stdout.splitlines()
        assert len(rec)==36 and all(int(q[3])==0 for line in rec for q in re.findall(r'\[(\d+),(\d+),(\d+),(\d+)\]',line))
        assert r.stdout==(ROOT/(stem+'.log')).read_text() and out.read_bytes()==(ROOT/(stem+'.txt')).read_bytes()
        if mode=='reduced':assert out.stat().st_size==0
        else:
            subprocess.run(['g++','-std=c++20','-O3',str(ROOT/'shore_environment.cpp'),'-o',str(tmp/'coarse')],check=True)
            # The replay executable reads its catalogue beside the original source file only.
            p=subprocess.run([str(tmp/'coarse'),str(ROOT),str(out),str(tmp/'live')],check=True,capture_output=True,text=True)
            assert (tmp/'live').stat().st_size==0
            print(p.stdout.strip(),flush=True)
        print('complete split models',len(rec),'threshold',level,'root reduction',mode,'terminal complete extensions',0,flush=True)
if __name__=='__main__':main(int(sys.argv[1]),sys.argv[2],sys.argv[3])
