"""Check all publication Lean modules in a fresh output directory."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

COLLECTION = Path(__file__).resolve().parents[1]
PROOF = COLLECTION / "proof"
CONFIG = COLLECTION / "lean"
CURRENT = "frontier20261202/"
MODULES = [
    "frontier20261107/research/target56/lower/LowerInput.lean",
    "frontier20261107/research/target56/lower/LowerMeaning.lean",
    CURRENT + "kernel/Extension.lean",
    CURRENT + "kernel/FullShore.lean",
    CURRENT + "kernel/NearFull.lean",
    CURRENT + "kernel/PeakShare.lean",
    CURRENT + "kernel/RowCredit.lean",
    CURRENT + "kernel/Endpoint.lean",
    CURRENT + "fifteen/lower54/Lower54.lean",
    CURRENT + "literature/PaletteBlock.lean",
    CURRENT + "literature/DegreeSevenWitness.lean",
    CURRENT + "parallel_triples/P10.lean",
]

def revisions(project):
    manifest = json.loads((project / "lake-manifest.json").read_text())
    return {entry["name"]: entry["rev"] for entry in manifest["packages"]}

def checked_output(command, cwd, env=None):
    work = subprocess.run(command, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=False)
    if work.stdout:
        print(work.stdout, end="", flush=True)
    work.check_returncode()
    return work.stdout

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cached-project", type=Path, help="Matching project that already has a Lake dependency cache")
    parser.add_argument("--lake", default="lake", help="Path to the Lake executable")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="sunflower54-lean-") as tmp:
        fresh = Path(tmp)
        for path in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            shutil.copyfile(CONFIG / path, fresh / path)
        project = args.cached_project.resolve() if args.cached_project else fresh
        if revisions(project) != revisions(CONFIG):
            raise RuntimeError("Pinned Lake dependency revisions do not match the supplied cache")
        version = checked_output([args.lake, "env", "lean", "--version"], project)
        if not re.search(r"\bversion 4\.26\.0,", version):
            raise RuntimeError("Lean 4.26.0 is required")
        if not args.cached_project:
            checked_output([args.lake, "exe", "cache", "get"], project)
        lean_path = subprocess.check_output([args.lake, "env", "printenv", "LEAN_PATH"], cwd=project, text=True).strip()
        env = os.environ.copy()
        env["LEAN_PATH"] = str(fresh) + os.pathsep + lean_path
        lean = subprocess.check_output([args.lake, "env", "which", "lean"], cwd=project, text=True).strip()
        for entry in MODULES:
            original = PROOF / entry
            target = fresh / original.name
            shutil.copyfile(original, target)
            print(entry, flush=True)
            log = checked_output([lean, "-o", target.with_suffix(".olean").name, target.name], fresh, env)
            if re.search(r"declaration uses 'sorry'|sorryAx|Lean\.ofReduceBool", log):
                raise RuntimeError(f"Incomplete or non-kernel declaration in {entry}")
        print(f"Checked {len(MODULES)} Lean source modules in a fresh output directory.")

if __name__ == "__main__":
    main()
