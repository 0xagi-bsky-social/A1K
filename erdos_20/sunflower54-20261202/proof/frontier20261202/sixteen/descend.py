"""Eighteen occupied sites at order 55, with the unique degree-sixteen point."""
from collections import Counter
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import time

from coverage import here,q,base,b18,ord17,rec


def replace_once(s,old,new):
    assert s.count(old)==1,old
    return s.replace(old,new)


def compile_cpp(p,flags=()):
    subprocess.run(["g++","-std=c++20","-march=native","-O3","-I"+str(rec),"-I"+str(b18),"-I"+str(base),
                    *["-D"+f for f in flags],p,"-o",p.with_suffix("")],check=True)


def domains():
    # Use ordinary-site degrees >=6. At 55 rows every co-occurring pair has
    # sum >=19 and the old codegree/degree table also gives c<=sum-16.
    s=(ord17/"locations55.cpp").read_text().replace("Dom=array<int,16>","Dom=array<int,17>")
    for a,b in [("span>16","span>17"),("min(16,span+1)","min(17,span+1)"),("k<16;++k","k<17;++k"),
                ("j<16;++j","j<17;++j"),("goal=220-d-6*16","goal=220-d-6*17"),("s<18?0","s<19?0")]:
        assert a in s
        s=s.replace(a,b)
    p=here/"ordinary_points.cpp";p.write_text(s);compile_cpp(p)
    subprocess.run([p.with_suffix(""),base/"all_links.txt",ord17/"degree55.txt","/dev/null",here/"possible_positions.txt"],check=True)
    masks=Counter()
    for l in (here/"possible_positions.txt").open():
        d,i,p,timeout=map(int,l.split())
        masks[d,i]|=1<<p
    idx=Counter()
    with (here/"domain55.txt").open("w") as f:
        for line in (base/"all_links.txt").open():
            d,*rs=map(int,line.split())
            if 6<=d<=15:
                print(d,masks[d,idx[d]],*sorted(rs),file=f);idx[d]+=1
    s=(ord17/"physical_marks.cpp").read_text().replace("constexpr int V=17","constexpr int V=18").replace(str(ord17/"domain55.txt"),str(here/"domain55.txt"))
    f=here/"marks18.cpp";f.write_text(s);compile_cpp(f)
    subprocess.run([f.with_suffix(""),base/"all_links.txt",here/"roles55.txt"],check=True)
    table={}
    for l in (here/"roles55.txt").open():
        a,k,d,w,x,y=map(int,l.split());table[a,k,d]=max(w,table.get((a,k,d),0))
    with (here/"exact55.txt").open("w") as out:
        for k,w in sorted(table.items()):print(*k,w,file=out)


def build():
    # The original reciprocal tables contain all ordinary link shapes up to
    # size 15. This program uses these unrestricted 18-site tables.
    h=(rec/"all_sites.hpp").read_text().replace("marked_reciprocal_", "reciprocal_")
    h=h.replace("int d=8;d<=15","int d=6;d<=15").replace("int k=8;k<=upper","int k=6;k<=upper").replace("int t=8*count","int t=6*count")
    assert not any(x in h for x in ["marked_reciprocal_","d=8;","k=8;","8*count"])
    (here/"ordinary_pair_geometry.hpp").write_text(h)
    s=(rec/"complete12.cpp").read_text()
    s=replace_once(s,'#include "all_sites.hpp"','#include "ordinary_pair_geometry.hpp"')
    s=replace_once(s,'#include "anchor16.hpp"','#include "anchor16.hpp"\n#include "'+str(ord17/"shared_gate.hpp")+'"')
    s=replace_once(s,"    Anchor16 anchor16;","    Anchor16 anchor16;SharedGate55 shared55;")
    s=replace_once(s,"    void solve(const Template& root,int index,int pt){",
                  f'    void solve(const Template& root,int index,int pt){{\n        shared55.load("{ord17}/shared_pair19.txt","{here}/exact55.txt");')
    for a,b in [(rec/"exact.txt",here/"exact55.txt"),(rec/"roles.txt",here/"roles55.txt"),
                (rec/"domain_masks.txt",here/"domain55.txt"),(rec.parent/"anchor_trace_words.txt",ord17/"anchor_pair19.txt")]:
        s=replace_once(s,str(a),str(b))
    s=replace_once(s,"if(n==55)edges=min(edges,546);","if(n==55)edges=min(edges,544);")
    s=replace_once(s,"assert(N==56&&V==18&&D==16&&minimumLower()==8&&minimumUpper()==12);",
                    "assert(N==55&&V==18&&D==16&&minimumLower()==6&&minimumUpper()==12);")
    s=replace_once(s,"compatible++;if(!anchor16.anchor(H,u,mapping,q))continue;",
                    "compatible++;if(!shared55.anchors(anchor16,H,u,mapping,q,firstSlice,qproj,commonVertex,qcommon))continue;")
    s=replace_once(s,"&& anchor16.full(fixed,D)","&& anchor16.full(fixed,D) && shared55.complete(H,u,mapping,q,firstWeight+secondWeight,firstSlice,qproj,commonVertex)")
    s=replace_once(s,"Cost anchorUpper=initialUpper;bool priced=true;","""Cost anchorUpper=initialUpper;bool priced=true;
            for(int j=0;j<PartialMarkPrices::count;j++){
                anchorUpper[j]-=6*(PartialMarkPrices::b[j]+PartialMarkPrices::c[j])*shared55.totalLoss;
                if(anchorUpper[j]<priceFloor[j])priced=false;
            }
            if(!priced)continue;""")
    s=replace_once(s,"void match(const Template& H,int u){ if(!secondaryCompatible(H.f,u))return;",
                    "void match(const Template& H,int u){ if(!secondaryCompatible(H.f,u))return;")
    f=here/"order55.cpp";f.write_text(s)
    fs=(rec/"untrackedcomplete12.flags").read_text().split()
    assert "TRACK_SHORE_PRICES" not in fs
    for e in (12,11):
        opts=[f"PARTNER{e}" if x=="PARTNER12" else x for x in fs]
        p=here/f"order55_{e}.cpp";p.write_text(s);compile_cpp(p,opts)
        (here/f"order55_{e}.flags").write_text(" ".join(opts)+"\n")


def run(ids):
    roots=[tuple(map(int,l.split()[1:])) for l in (base/"pairwide_links.txt").open() if l.split()[0]=="16"]
    for i in ids:
        link=roots[i];span=max(link).bit_length()
        # The two exceptional small-span roots have ordinary 55/18 receipts.
        assert i not in (27,36)
        e=12 if 16+11*span+15*(17-span)<220 else 11
        assert 16+(e-1)*span+15*(17-span)<220
        exe=here/f"order55_{e}"
        files=[exe,here/"exact55.txt",here/"roles55.txt",here/"domain55.txt",
               ord17/"anchor_pair19.txt",ord17/"shared_pair19.txt",b18/"role_score_low.txt",
               b18/("pairwide_links.txt" if e==12 else "all_links.txt"),rec/"edge_scores.txt",
               *(rec/f"reciprocal_15{s}.txt" for s in ["","_graphs","_corners","_weights"])]
        key=hashlib.sha256(b"".join(hashlib.sha256(f.read_bytes()).digest() for f in files)).hexdigest()
        name=here/f"root55_{i}_{key[:12]}"
        sg=name.with_suffix(".segments");token=f"{key} 55 16 {i} -1"
        if not sg.exists():sg.write_text(token+"\n")
        t=time.monotonic()
        print("start",i,"partner",e,flush=True)
        with name.with_suffix(".out").open("w") as f:
            subprocess.run([exe,"55","16",str(i),"-1"],check=True,cwd=b18,stdout=f,
                           env=dict(os.environ,SUN18_MINIMUM_LOWER="6",SUN18_MINIMUM_UPPER="12",
                                    SUNFLOWER_SEGMENT_FILE=str(sg),SUNFLOWER_SEGMENT_KEY=token))
        print(name.with_suffix(".out").read_text().splitlines()[-1],"wall",round(time.monotonic()-t),flush=True)


if __name__=="__main__":
    for a in sys.argv[1:]:
        if a=="domains":domains()
        elif a=="build":build()
        else:run([int(a)])
