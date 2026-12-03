"""Bind the terminal computational records of two degree-sixteen sectors to root catalogues."""
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path


here = Path(__file__).resolve().parent
work = here.parents[1]
q = work / "frontier20261127"
base = work / "frontier20261120_push/next"
b18 = q / "board18_general"
b17 = q / "board17_general"
rec = q / "single16/reciprocal18"
ord17 = q / "single16/order55_board17"
shore = q / "shore_price_replay"
manifest = {}


def digest(f):
    h = hashlib.sha256()
    with f.open("rb") as src:
        for part in iter(lambda: src.read(2**20), b""):
            h.update(part)
    manifest[str(f)] = h.hexdigest()
    return h.digest()


def key(files, nested=True):
    if nested:
        return hashlib.sha256(b"".join(digest(f) for f in files)).hexdigest()
    h = hashlib.sha256()
    for f in files:
        digest(f)
        with f.open("rb") as src:
            for part in iter(lambda: src.read(2**20), b""):
                h.update(part)
    return h.hexdigest()


def read_result(path, n, i):
    digest(path)
    line = path.read_text().splitlines()[-1]
    match = re.fullmatch(
        rf"result {n} 16 {i} -1 threshold (\d+) alignments (\d+) pruned (\d+) "
        rf"leaves (\d+) colored (\d+) open 0 peak pool (\d+)",line
    )
    assert match, (path,line)
    threshold, aligns, prunes, leaves, colors, peak = map(int,match.groups())
    assert threshold>0 and aligns>0 and leaves>0
    return threshold, [aligns,prunes,leaves,colors,0,peak]


def journal(path,n,i,commit,counts):
    digest(path)
    with path.open() as src:
        assert src.readline().strip()==f"{commit} {n} 16 {i} -1"
        seen={}
        duplicates=0
        for line in src:
            role,donor,*xs=map(int,line.split())
            assert len(xs)==6 and min(xs)>=0
            t=(role,donor)
            if t in seen:
                assert seen[t][:5]==xs[:5]
                seen[t][5]=max(seen[t][5],xs[5]);duplicates+=1
            else:
                seen[t]=xs
        total=[sum(v[j] for v in seen.values()) for j in range(5)]+[max(v[5] for v in seen.values())]
        assert total==counts,(path,total,counts)
        if duplicates:
            assert n==56 and i in (24,26)
            # A split restart appended duplicate records. Reconstruct the distinct
            # keyed table and let the rebuilt solver visit every required key.
            token=f"{commit} {n} 16 {i} -1"
            with tempfile.TemporaryDirectory(dir=here) as d:
                merged=Path(d)/"deduplicated.segments"
                merged.write_text(token+"\n"+"".join(" ".join(map(str,[*t,*xs]))+"\n" for t,xs in seen.items()))
                initial=merged.read_bytes()
                output=subprocess.check_output([here/"rebuilt",str(n),"16",str(i),"-1"],cwd=b18,
                    text=True,env=dict(os.environ,SUN18_MINIMUM_LOWER="8",SUN18_MINIMUM_UPPER="12",
                    SUNFLOWER_SEGMENT_FILE=str(merged),SUNFLOWER_SEGMENT_KEY=token))
                assert output.splitlines()[-1]==path.with_suffix(".out").read_text().splitlines()[-1]
                assert merged.read_bytes()==initial
            print("normalized repeated segments",i,"duplicates",duplicates,"unvisited 0 new 0 strict totals match")
    return len(seen)


def load_catalogue(f):
    digest(f)
    return [tuple(map(int,line.split()[1:])) for line in f.open() if line.split()[0]=="16"]


if __name__=="__main__":
    models=load_catalogue(base/"all_links.txt")
    for path in [b18/"all_links.txt",b18/"pairwide_links.txt",b17/"pairwide_links.txt"]:
        assert load_catalogue(path)==models
    assert len(models)==37 and all(len(set(rows))==16 for rows in models)
    total=0;segs=0
    inputs=[rec.parent/"anchor_trace_words.txt",rec/"untrackedcomplete12",b18/"pairwide_links.txt",b18/"role_score_low.txt",
            *(rec/s for s in ("exact.txt","roles.txt","domain_masks.txt","marked_reciprocal_15.txt",
            "marked_reciprocal_15_corners.txt","marked_reciprocal_15_graphs.txt","marked_reciprocal_15_weights.txt","edge_scores.txt"))]
    commit=key(inputs)
    assert commit.startswith("d6d0a719528d")
    ordinary=q/".compiler_tmp/ordinary56sixteen18"
    second=key([ordinary,b18/"role_score_low.txt",rec.parent/"anchor_trace_words.txt",b18/"pairwide_links.txt",
                *(rec/s for s in ("exact.txt","roles.txt","domain_masks.txt","edge_scores.txt")),*sorted(rec.glob("marked_reciprocal_*.txt"))],False)
    assert second.startswith("850459d77257")
    for i,rows in enumerate(models):
        span=max(rows).bit_length()
        if i in (27,36):
            assert 16+10*span+15*(17-span)<224
            out=b18/f"case_56_16_{i}.log"
            t,v=read_result(out,56,i)
            record=[i,t,*v]
            assert record in list(map(json.loads,(b18/"eighteen_D16_roots.jsonl").read_text().splitlines()))
            segments=0
        else:
            assert 16+11*span+15*(17-span)<224
            c=second if i in (0,1,3) else commit
            root=shore/f"board18_56_16_{i}_{c[:12]}" if c==second else rec/f"56_16_{i}_{c[:12]}"
            t,v=read_result(root.with_suffix(".out"),56,i)
            segments=journal(root.with_suffix(".segments"),56,i,c,v)
        print(56,18,i,span,*v,segments)
        total+=v[2];segs+=segments
    print("56/18 degree sixteen covered 37/37 placements",total,"keyed donor segments",segs,"open 0")
    files=[ord17/"untrackeddonor17",*(ord17/s for s in ("physical_exact.txt","physical_roles.txt","anchor55.txt","domain55.txt")),
           *(b17/s for s in ("role_score_low.txt","pairwide_links.txt","reciprocal_15.txt","reciprocal_15_graphs.txt",
                            "extended_tables/reciprocal_15_corners.txt","extended_tables/reciprocal_15_weights.txt","edge_scores.txt"))]
    c=key(files)
    assert c.startswith("16d211969f2c")
    total=segs=0
    for i,rows in enumerate(models):
        span=max(rows).bit_length()
        assert span<=16 and 16+11*span+15*(16-span)<220
        root=ord17/f"55_17_16_{i}_{c[:12]}"
        _,v=read_result(root.with_suffix(".out"),55,i)
        segments=journal(root.with_suffix(".segments"),55,i,c,v)
        print(55,17,i,span,*v,segments);total+=v[2];segs+=segments
    print("55/17 degree sixteen covered 37/37 placements",total,"keyed donor segments",segs,"open 0")
    for f in (b18/'eighteen_D16_roots.jsonl',b18/'higher18_jobs.py',b18/'build_higher18.py',shore/'sixteen18.py',
              ord17/'untracked.py',rec/'untrackedcomplete12.flags',ord17/'untrackeddonor17.flags',Path(__file__)):
        digest(f)
    (here/"coverage_sha256.json").write_text(json.dumps(manifest,indent=2)+"\n")
