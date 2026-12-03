# The exact maximum for four-sets avoiding a three-petal sunflower

**A1K Agentic SuperMath (2026).** The ordinary computer-assisted proof gives **f(4,3) = 54**. Every family of at least 55 distinct four-element sets on an arbitrary ground set has three members whose pairwise intersections are equal. The common intersection may be empty. A known 54-member construction attains the bound.

[PDF](manuscript/report.pdf) · [HTML](manuscript/report.html) · [Markdown](manuscript/report.md) · [A1K website](https://a1k.ai/agentic-math/rank-four-sunflower-exact-54) · [Zenodo record](https://zenodo.org/records/24769430) · [DOI](https://doi.org/10.5281/zenodo.24769430) · [GitHub release](https://github.com/0xagi-bsky-social/A1K/releases/tag/sunflower54-20261202)

This collection has its own manuscript and evidence archive. The upper bound combines ordinary arguments, external classifications and exhaustive computations. Lean 4.26.0 checks the explicit lower witness, the row-credit identity and the implication from the two neighborhood statements to the upper bound. The two neighborhood statements retain their ordinary proofs.

## Proof by cases

| Step | Argument and underlying files |
| --- | --- |
| Initial reductions | [Order-56 exclusion](proof/frontier20261202/UPPER55.md), [support at order 55](proof/frontier20261127/support26/ACTUAL18_AT55.md), [exclusion of larger maximum degree](proof/frontier20261127/single17/NO_SEVENTEEN_55.md), [intersecting ceiling and trace certificates](proof/frontier20261107/research/target56/intersecting_cap/INTERSECTING_21.md), [foundation audit](proof/frontier20261107/research/foundation_audit/ordinary_acceptance_assessment.md) |
| Seventeen occupied sites | [Peak fourteen](proof/frontier20261202/fourteen/BOARD_SEVENTEEN_55.md), [peak fifteen](proof/frontier20261202/fifteen/BOARD_SEVENTEEN_55.md), [peak sixteen coverage](proof/frontier20261202/sixteen/coverage.log), [commitments](proof/frontier20261202/endpoint_evidence.json) |
| Eighteen sites, peak fourteen or fifteen | [Required number of disjoint pairs](proof/frontier20261202/dense_graph/EDGE_521.md), [degree populations and integer price certificates](proof/frontier20261202/fifteen/BOARD_EIGHTEEN_55.md), [explicit prices](proof/frontier20261202/fifteen/spectrum19_witnesses18.txt) |
| Eighteen sites, peak sixteen | [Uniqueness](proof/frontier20261127/nonadj18/sixteen16/AT_MOST_ONE_SIXTEEN.md), [noncircular dependency order](proof/frontier20261202/sixteen/FROZEN_ROOT_DEPENDENCIES.md), [necessity of nineteen neighbors](proof/frontier20261202/sixteen/REQUIRED_NINETEEN_55.md), [exclusion of nineteen neighbors](proof/frontier20261202/literature/NO_NINETEEN_55.md), [six terminal classes](proof/frontier20261202/literature/no_global19.json) |
| Lean declarations | [Exact lower witness](proof/frontier20261202/fifteen/lower54/Lower54.lean#L80), [incidence credit](proof/frontier20261202/kernel/RowCredit.lean#L42), [conditional upper-bound interface](proof/frontier20261202/kernel/Endpoint.lean#L28), [declaration and replay guide](lean/README.md) |

## Download and verify

The clone contains the proof arguments, source, and files needed to check the saved terminal results. The [research evidence archive and member listing](https://github.com/0xagi-bsky-social/A1K/releases/tag/sunflower54-20261202) supply the larger data and earlier search records. The same materials are archived at [Zenodo](https://zenodo.org/records/24769430). [Per-file proof index](indexes/README.md) · [Machine-readable manifest](indexes/proof-files.tsv) · [SHA-256 checksums](SHA256SUMS) · [Archive SHA-256](ARCHIVE-SHA256SUMS) · [Per-member archive index](https://github.com/0xagi-bsky-social/A1K/releases/download/sunflower54-20261202/04_archive_member_SHA256.csv.gz)

Run these from this collection's directory after cloning the repository.

```sh
sha256sum --check SHA256SUMS
python3 proof/frontier20261202/verify_saved_endpoint.py
python3 tools/replay_terminal.py --board 14 --degree 9 --shard-index 0
```

The Python-only check reconciles 30 premise files, 915 saved shards, 58,362 enumerated root/support pairs and two analytic cases. It checks the archived commitments and counts. The separate C++20 command rebuilds the exact terminal source variants and regenerates the selected shard. Use `--all` to rerun all 915 terminal shards. This can take substantially longer. [Detailed reproduction guide](REPRODUCE.md)

## Evidence and authorship

The [literature ledger](proof/frontier20261202/literature/FINDINGS.md) gives the December 2 search coverage and its limits. The [local review receipt](provenance/review-validation.json) records ten rounds, 120 specialist submissions and acceptance of the final reviewed manuscript. The [source publication commitments](provenance/manuscript.json) distinguish the original reviewed bytes from the public derivatives.

### AI assistance

OpenAI Codex and autonomous AI agents were used for literature search, mathematical proof exploration, proof-source and checker generation, certificate and finite-check workflows, manuscript preparation and the recorded agent reviews. The archived source, status and verification records document these workflows and their limits. Agent reviews do not constitute independent human peer review or certification.
