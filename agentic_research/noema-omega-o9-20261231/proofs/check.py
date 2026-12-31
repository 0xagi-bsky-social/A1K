"""Recheck the archival sources, supplement and axiom inventory using Lean 4.33.1."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def run(env, *args):
    result = subprocess.run(["lean", *args], cwd=ROOT, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
    require(result.returncode == 0, result.stdout)
    return result.stdout


def check(build):
    env = dict(os.environ, LEAN_PATH=str(build))
    version = run(env, "--version").strip()
    print(version, flush=True)
    require("version 4.33.1," in version, "Use Lean 4.33.1 as pinned in lean-toolchain.")
    records = json.loads((ROOT / "sources.json").read_text(encoding="utf-8"))["files"]
    for path, item in records.items():
        require(hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == item["sha256"],
                f"Archival source differs from the inventory: {path}")
    for name in ("Joint9.lean", "Wire9.lean"):
        require((ROOT / "report" / name).read_bytes().startswith((ROOT / "evidence" / name).read_bytes()),
                f"Unexpected change in shared text: {name}")

    # Each archive member is checked separately. Only the three modules imported
    # by the supplement receive object files, all freshly built in this run.
    modules = {"report/Prune.lean", "report/Wire9.lean", "evidence/Guard.lean"}
    inventory = {}
    for path in [*records, "Supplement.lean"]:
        text = (ROOT / path).read_text(encoding="utf-8")
        namespaces = set(re.findall(r"^namespace (\w+)", text, re.M))
        require(len(namespaces) == 1, f"Check theorem extraction for {path}")
        namespace = namespaces.pop()
        names = [f"{namespace}.{name}" for name in re.findall(r"^theorem (\w+)", text, re.M)]
        require(names, f"No named theorems in {path}")
        # Append queries in a temporary copy to inspect even the historical
        # helper declarations that lacked their own #print command.
        local = build / Path(path).name
        local.write_text(text + "\n" + "".join(f"#print axioms {name}\n" for name in names),
                         encoding="utf-8")
        args = ["-o", str(local.with_suffix(".olean"))] if path in modules else []
        output = run(env, "-DwarningAsError=true", *args, str(local.relative_to(ROOT)))
        deps = {}
        for name in names:
            match = re.search(r"^'" + re.escape(name) +
                              r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                              output, re.M)
            require(match is not None, f"Missing axiom output for {name}\n{output}")
            used = sorted(v.strip() for v in (match[1] or "").split(",") if v.strip())
            require(set(used) <= ALLOWED, f"Unexpected dependency in {name}: {used}")
            deps[name] = used
        inventory[path] = deps
        print(f"PASS  {path}  ({len(names)} named theorems)", flush=True)
    return inventory


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="leancheck_", dir=ROOT) as temp:
        result = check(Path(temp))
    reference = json.loads((ROOT / "axioms.json").read_text(encoding="utf-8"))
    require(result == reference, "The axiom report differs from axioms.json.")
    names = set().union(*(set(v) for v in result.values()))
    print(f"Verified {len(names)} distinct names in {len(result)} sources. Axiom inventory matches.")
    subprocess.run([sys.executable, "-B", str(ROOT / "examples.py")], check=True)
