"""Rebuild the terminal C++ search and verify selected archived shard streams."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

COLLECTION = Path(__file__).resolve().parents[1]
PROOF = COLLECTION / "proof"
SRC = PROOF / "frontier20261202/literature"
CATALOGUE = PROOF / "frontier20261120_push/next/all_links.txt"
COMPILER = json.loads((SRC / "global19_binaries.json").read_text())["replays"]
VARIANTS = {
    "d2gen19-fast": "nineteen_fast.cpp",
    "d2gen14-fast": "nineteen_fast13.cpp",
    "d2gen14-global19": "global19_exact14.cpp",
    "d2-price-global19": "global19_price.cpp",
}

def check(actual, expected, context):
    if actual != expected:
        raise RuntimeError(f"{context}: expected {expected!r}, received {actual!r}")

def run_build(tmp):
    """Use the exact checked transformations from the research code in isolation."""
    for source in ("shore20_independent.cpp", "price_nineteen.cpp"):
        shutil.copyfile(SRC / source, tmp / source)
    for name in ("build_nineteen_fast.py", "build_global19_price.py"):
        script = (SRC / name).read_text()
        (tmp / name).write_text(script.replace("/tmp/", tmp.as_posix() + "/"))
    for script, args in (("build_nineteen_fast.py", ["12"]), ("build_nineteen_fast.py", ["13"]), ("build_global19_price.py", [])):
        subprocess.run([sys.executable, str(tmp / script), *args], check=True)
    shutil.copyfile(tmp / "nineteen_fast13.cpp", tmp / "global19_exact14.cpp")
    flags = COMPILER["d2gen14-global19"]["flags"]
    subprocess.run(["g++", "-std=c++20", "-O3", *flags, str(tmp / "global19_exact14.cpp"),
                    "-o", str(tmp / "d2gen14-global19")], check=True)
    for binary, source in VARIANTS.items():
        check(sha256((tmp / source).read_bytes()).hexdigest(), COMPILER[binary]["source"], source)
        actual = sha256((tmp / binary).read_bytes()).hexdigest()
        result = "matches archived binary" if actual == COMPILER[binary]["binary"] else "binary differs, source identical"
        print(f"{binary}: {result}", flush=True)

def stages(args):
    if args.all:
        if args.board is not None or args.degree is not None or args.shard_index is not None:
            raise ValueError("Use --all by itself")
        return [(b, d) for b in (13, 14) for d in (9, 10, 11)]
    if args.board is None or args.degree is None:
        raise ValueError("Use --board and --degree, or --all")
    return [(args.board, args.degree)]

def run_shard(tmp, receipt_path):
    data = json.loads(receipt_path.read_text())
    board, degree = data["board"], data["degree"]
    ids = receipt_path.with_suffix(".ids")
    check(list(map(int, ids.read_text().split())), data["roots"], f"{ids.name} root list")
    if board == 13:
        generator = "d2gen19-fast"
    elif degree == 10:
        generator = "d2gen14-global19"
    else:
        generator = "d2gen14-fast"
    command = [tmp / generator, CATALOGUE, str(degree), "19", str(degree), "-1", "all", ids]
    output = tmp / "price.out"
    digest = sha256()
    tail = b""
    with output.open("wb") as saved, subprocess.Popen(command, stdout=subprocess.PIPE) as gen, \
            subprocess.Popen([tmp / "d2-price-global19", "16", "19"], stdin=subprocess.PIPE, stdout=saved) as price:
        for chunk in iter(lambda: gen.stdout.read(128 * 1024), b""):
            digest.update(chunk)
            tail = (tail + chunk)[-1024:]
            price.stdin.write(chunk)
        price.stdin.close()
        check(gen.wait(), 0, "generator exit status")
        check(price.wait(), 0, "pricer exit status")
    check(digest.hexdigest(), data["stream_sha256"], f"{receipt_path.name} stream SHA-256")
    check(sha256(output.read_bytes()).hexdigest(), data["output_sha256"], f"{receipt_path.name} price SHA-256")
    last = tail.splitlines()[-1].decode().split()
    check(last[:4], ["degree", str(degree), "roots", str(len(data["roots"]))], "generator root count")
    check(int(last[-3]), data["nodes"], "visited nodes")
    check(int(last[-1]), data["generated"], "completed neighborhoods")
    check(data["open"], 0, "archived residual count")
    check(bool(re.fullmatch(r"witnesses (\d+) closed \1 open 0 finished_input 1\n?", output.read_text())), True,
          "pricing terminal status")
    print(f"B{board}/d{degree} {receipt_path.stem}: {data['nodes']} nodes, {data['generated']} marks, matches", flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--board", type=int, choices=(13, 14))
    parser.add_argument("--degree", type=int, choices=(9, 10, 11))
    parser.add_argument("--shard-index", type=int, help="Zero-based shard number ordered by the first root ID")
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    steps = stages(args)
    expected_catalogue = json.loads((SRC / "global19_full_stage.json").read_text())["catalogue_sha256"]
    check(sha256(CATALOGUE.read_bytes()).hexdigest(), expected_catalogue, "root catalogue")
    selected = []
    for board, degree in steps:
        shards = sorted((SRC / f"global19_{board}_{degree}").glob("*.json"),
                        key=lambda p: int(p.stem.split("-")[0]))
        if args.shard_index is not None:
            if not 0 <= args.shard_index < len(shards):
                parser.error(f"--shard-index must be between 0 and {len(shards)-1}")
            shards = [shards[args.shard_index]]
        selected.extend(shards)
    if args.all:
        check(len(selected), 915, "total shards")
    with TemporaryDirectory(prefix="sunflower54-terminal-") as directory:
        temp = Path(directory)
        run_build(temp)
        for receipt in selected:
            run_shard(temp, receipt)
    print(f"Verified {len(selected)} rebuilt shard stream(s).")

if __name__ == "__main__":
    main()
