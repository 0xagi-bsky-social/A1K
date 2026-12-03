"""Recompile and replay single-root searches on every unrestricted maximum-link input."""
import argparse
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from replay_max_shore import indices
from check_maxeight import parse
from shore_coverage import receipt

ROOT=Path(__file__).resolve().parent


def check(k, data):
    rows=parse(data)
    required=indices(k,18)
    assert rows.keys()==required, (k, sorted(required-rows.keys())[:12])
    rest={i for i,(_,_,cut,n) in rows.items() if cut or n}
    return rest,sum(z[1] for z in rows.values())


def replay(k):
    receipt("ambient18-"+str(k))
    with TemporaryDirectory(prefix="a1k_unmarked_twenty_") as temp:
        exe=Path(temp)/"global_root"
        run(["g++","-std=c++20","-O3","-mpopcnt",ROOT/"max_shore_clique.cpp","-o",exe],check=True)
        # Thirteen free noncentral shore sites, thirteen in the exterior,
        # one fixed root, no mate flag, no choice of a second root.
        args=[exe,ROOT,str(k),"1000000","0","100000","13","-","local","-","13","deep13"]
        target=ROOT/("unmarked_fresh_"+str(k)+".log")
        with target.open("w") as output:
            run(args,stdout=output,check=True)
        rest,nodes=check(k,target.read_text())
        print("maximum",k,"input",len(indices(k,18)),"nodes",nodes,"extra passes",len(rest),flush=True)
        if rest:
            ids=Path(temp)/"ids"
            ids.write_text("".join(str(i)+"\n" for i in sorted(rest)))
            args[3]="10000000";args[9]=ids
            more=ROOT/("unmarked_fresh_tail_"+str(k)+".log")
            with more.open("w") as output:
                run(args,stdout=output,check=True)
            tail=parse(more.read_text())
            assert tail.keys()==rest and all(cut==n==0 for _,_,cut,n in tail.values()),tail
        print("maximum",k,"all unmarked inputs excluded",flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("maximum",choices=[9,10],type=int)
    replay(parser.parse_args().maximum)
