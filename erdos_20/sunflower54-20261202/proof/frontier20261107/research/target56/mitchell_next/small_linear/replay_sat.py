"""Rebuild the archived pilot formulas and validate their selector contents independently."""
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from finite_sat import generate

here = Path(__file__).resolve().parent
boards = json.loads((here / 'boards.json').read_text())
records = (here / 'sat_pilots.jsonl').read_text().splitlines()
records.extend((here / 'overlap_pilot.jsonl').read_text().splitlines())
with TemporaryDirectory() as folder:
    temp = Path(folder)
    checker = temp / 'selector_check'
    subprocess.run(['g++', '-std=c++20', '-O2', str(here / 'selector_check.cpp'), '-o', str(checker)], check=True)
    for line in records:
        pilot = json.loads(line)
        core = boards[str(pilot['size'])][pilot['type']]['core']
        filename = temp / 'instance.cnf'
        overlap = 'overlap_constraints' in pilot
        pool, variables, clauses = generate(core, filename, overlap=overlap)
        with filename.open('rb') as src:
            digest = hashlib.file_digest(src, 'sha256').hexdigest()
        assert (digest, variables, clauses) == (pilot['sha256'], pilot['variables'], pilot['clauses'])
        metadata = temp / 'selectors.txt'
        metadata.write_text(' '.join(map(str, [len(core), *core, len(pool), *pool])))
        print('Board', pilot['size'], pilot['type'], 'overlap cuts', overlap, 'DIMACS hash matched', flush=True)
        subprocess.run([str(checker), str(filename), str(metadata)], check=True)
