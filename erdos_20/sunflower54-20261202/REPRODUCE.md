# Reproduction guide

[Collection](README.md) · [Per-file index](indexes/README.md) · [Lean build](lean/README.md)

## Saved endpoint verification

From the collection directory, run:

```sh
sha256sum --check SHA256SUMS
python3 proof/frontier20261202/verify_saved_endpoint.py
```

The endpoint checker reads the 30 committed dependency paths and validates the actual root sets, journal hashes, stream commitments and terminal counts. It expects Python 3 and no third-party modules. It reports 302,813,584 visited nodes, 11,486,223 complete marked neighborhoods and zero residuals.

## Rebuild the terminal generators

A C++20 compiler and Python 3 are sufficient to regenerate the six terminal strata from the shipped triple-link catalogue. The documented original compiler is GCC 14.2. The replay compares generated source digests, enumeration stream digests, pricing output digests and terminal counts. It reports binary-byte identity separately because compiler versions can change executable bytes.

```sh
python3 tools/replay_terminal.py --board 14 --degree 9 --shard-index 0
python3 tools/replay_terminal.py --board 13 --degree 10
python3 tools/replay_terminal.py --all
```

The first command reruns one shard from a fresh temporary directory. The second repeats one stratum, and the third repeats all six. The analytic degree-ten exclusions are documented separately. [Terminal mathematical reductions](proof/frontier20261202/literature/GLOBAL_NINETEEN_WORKING.md) · [Full shard domains](proof/frontier20261202/literature/global19_full_stage.json) · [Analytic exclusion](proof/frontier20261202/literature/P10_SMALL_ROOT.md)

## Earlier proof inputs and reproduction scope

Download the [research evidence archive](https://github.com/0xagi-bsky-social/A1K/releases/tag/sunflower54-20261202) and its member listing or obtain both from [Zenodo](https://zenodo.org/records/24769430). Verify the archive SHA-256 against [the committed checksum](ARCHIVE-SHA256SUMS) before extraction. The [per-member archive index](https://github.com/0xagi-bsky-social/A1K/releases/download/sunflower54-20261202/04_archive_member_SHA256.csv.gz) includes individual SHA-256 digests, logical sizes and hardlink relationships. Use a scratch directory for the earlier search records. The archive preserves the archived work-tree paths; the `proof/` directory in the clone uses those same relative paths for its tracked subset. The early checkers may require relocation of their recorded original absolute paths or rebuilding executables from the accompanying source.

The [proof and artifact register](proof/frontier20261202/endpoint_evidence.json) identifies the initial support and point-degree reductions and terminal sectors. The [external census assessment](proof/frontier20261107/research/foundation_audit/ordinary_acceptance_assessment.md) records the finite classification imported from [Falk's fixed source revision](https://github.com/thomas-falk-research/sunflower-formal/tree/daee186ad4f28b7ee6006cdca1749c5b76534dad). The complete historical upstream run has its own toolchain and verification scope. The GitHub terminal replay concerns the six final strata; the earlier classifications, older sector computations and cross-host full re-execution have their own records.

The archive contains original historical paths and saved variants, including older branches explored during research. Use the indexed arguments and their cited receipts for the actual proof chain.
