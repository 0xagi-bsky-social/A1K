# Falk census: ordinary algorithm completeness and evidence boundaries

Source inspection on7 November2026, at `thomas-falk-research/sunflower-formal` commit `daee186ad4f28b7ee6006cdca1749c5b76534dad`. Exact retrieved sources, query/output records, Git blob identifiers, and SHA256 commitments are saved beside this note. Every decoded file in `source_manifest.json` was checked against its Git blob SHA1 using the actual byte length. No search, C build, nauty execution, Coq build, or10¹¹-node replay was run in this audit.

## What “VALIDATED, not PROVEN” denotes here

The repository explicitly claims a complete arbitrary-support census and a second exhaustive computation corroborating H27. Its distinction is between that computation and a proof certificate that a small trusted checker can validate. `docs/ladder/iota4_replication/README.md` names nauty2.8.8, gcc13.3.0, the C programs, McKay's theorem, and bookkeeping as the trust base. The top-level README separates kernel-proved results, kernel results with named hypotheses, and computation without a certificate. `docs/census_certification.md` says the formal stages1–2 are done and large-scale stages3–5 have not started.

Thus `CensusL classes21 21` is an explicit unresolved premise of the Coq theorem. It is not an unsupported mathematical conjecture in the external record: the author provides a concrete exhaustive-classification claim, code, a ledger, recovered classes, controls and cross-checks. Conversely, neither the label “exhaustive” nor the absence of a reported counterexample constitutes a new independent proof in this session. The question is whether the ordinary correctness and execution chain has been established to the chosen assurance level. Absence of a kernel certificate, on its own, does not negate an ordinary computer-assisted argument.

For comparison, Axante et al. explicitly present H27 as a computer-assisted proof: their Lemma6.6 establishes canonical-construction coverage and Proposition6.7 combines it with the completed depth6 subtrees. It is not a compact proof-certificate argument. That makes the ordinary assurance type comparable, while the full21–27 class list remains a stronger result requiring an additional data-recovery and coverage chain. [Primary paper, §6.3](https://arxiv.org/html/2609.06175v1#S6.SS3).

## The searched universe and why128 columns do not restrict it

The relevant invocation is K=4, M=28, INTER=1, COLCAP=128. Rows are distinct4-element sets; all pairs of rows intersect; no three rows have equal pairwise intersections. These properties are hereditary under row deletion. An intersecting family of r four-sets uses at most4+3(r−1)=3r+1 points: order the sets arbitrarily; every later set meets the first and introduces at most3 points. At r≤28 this is at most85. Hence the fixed128 point columns,64 row slots, and192 incidence-graph vertices exceed the target requirements (28+85=113). This is an ordinary arbitrary-support reduction, not an unexplained support cutoff.

Used labels are consecutive initially and whenever new columns are appended. An abstract new member is represented by a subset of existing labels plus a block of consecutive fresh labels. The identities of the fresh points have no prior incidence, so this normalization loses no extension up to relabeling. A row deletion in the abstract parent operation also removes any newly unused columns; there is no need to retain isolated point labels in the parent.

## Candidate generation is complete

`isearch.c:62–75` rejects exactly repeats, nonintersecting additions, and a triple with equal pairwise intersections. For K4, the predicate is the intended one, including empty core. `branch` and `fill` at lines91–145 produce the possible normalized additions.

For any intended hitting set S, consider the first existing row not yet hit by the selected points. The branch choosing the least point of S in that row is available; all earlier choices in that row are marked forbidden. Follow this rule until every existing row is hit. The residual old points of S are then available to `fill` in increasing order, and all fresh points form the one normalized terminal block. No point of S was forbidden along this path. Thus every valid addition is generated. Conversely each candidate has exactly K points and is checked by `valid_new`. The least-hit rule also makes this path unique, although mere coverage would not need that uniqueness.

The header's explanation at lines107–111 matches this reasoning. The nauty-free brute-force candidate test is useful corroboration, not its universal mathematical justification. Its harness prints failures but returns exit0 regardless; an external test runner must inspect that printed failure count rather than infer success solely from its exit status.

## Canonical deletion and parent-orbit reduction

For a child family G, assign each row the isomorphism-invariant value

    100000·Σ_(v in row)deg_G(v) + Σ_(v in row)deg_G(v)².

The large coefficient implements the intended ordered pair on this domain; even if it merely combined two invariants noninjectively, it would still define an invariant minimum class. Color the incidence graph's row vertices by this value and its point vertices by degree, maintaining distinct row/point color classes (`run_nauty`, lines173–195). These are intrinsic refinements, so they preserve exactly the set-system automorphisms. Canonical labeling chooses the row occupying the last canonical position among the minimum-invariant rows. Its entire child-automorphism orbit is the canonical deletion orbit.

Different canonical labelings of the same colored graph differ by an automorphism. Hence the selected orbit, rather than a particular raw row number, is invariant under relabeling. This is the key nonlocal property entrusted to nauty's canonical labeling. The program's cheap rejection `inv[new] != minimum` only rejects a row outside this orbit. Where the minimum is tied, acceptance compares nauty's full orbit identifiers of the appended and selected rows (`expand`, lines260–272).

For each parent, nauty generators act on existing point labels and fix the normalized fresh block. `orbit_reps`, lines205–232, unions a candidate with each generator image and retains one representative of each resulting component. Equality is checked against the actual128-bit mask in the hash table; a hash collision alone never identifies two candidates. Closure under generators computes their generated-group orbits. A missing candidate image causes an explicit error. Correct automorphisms can only identify isomorphic extensions. Full parent-group generation gives uniqueness; less merging would merely duplicate extension work, provided the full canonical-child orbit test remains correct.

The construction therefore has the usual canonical-path induction. Given a valid child G, delete a row in its selected orbit and discard unused columns. Its parent remains valid. By induction a normalized isomorphic parent is visited. Candidate completeness supplies an isomorphic augmentation; parent-orbit reduction retains a representative of that augmentation orbit. The appended row lies in the canonical deletion orbit of the resulting child, so the child passes. Repeating downward reaches the unique one-row family (and the empty root). Thus every valid class of size≤28 occurs. Uniqueness follows because two accepted isomorphic children induce isomorphic canonical parents and, within that parent, the same extension orbit. This is the specialization of McKay's canonical-construction theorem to the inspected code, not a claim that the C program was formally verified. McKay's Theorem1 and Lemma2 give the general invariant-orbit formulation. [Author-hosted primary paper, pp.5–6 and10](https://users.cecs.anu.edu.au/~bdm/papers/orderly.pdf).

## The optimized search has the same target predicate

`isearch2.c` changes two operations only, as checked by a complete textual diff against `isearch.c`.

First, it precomputes old pair intersections and groups old rows by their traces on the candidate S. A forbidden triple requires the two traces to agree and their old pair intersection to equal that trace. Checking only within trace buckets is therefore equivalent. The four-point candidate has at most16 traces, so the fixed four-point/16-bucket implementation is adequate for the actual K4 run. This audit does not claim it is a generic implementation for K>4.

Second, adding a candidate increases each used point degree d to d+1, changing an old row's invariant by100000+2d+1 for each shared point. The incremental update in `expand` is algebraically the same invariant as the original recomputation. The new row's invariant is computed directly. Early rejection occurs only after finding an old row with smaller invariant; when that does not happen all old invariants have been initialized before nauty is called. The global trace-intersection buffer is used only while generating the full candidate vector, before recursive children can overwrite it.

No additional feasibility pruning, maximum-support heuristic, timeout, bound from a conjecture, or special exceptional-family rejection appears in either relevant search. The stopping conditions are a found28-row target, the selected emission depth, or exhaustion of candidates. Resource or process failures are a separate execution-evidence question.

## Sharding and recovering the listed classes

An emitted depth6 node is already accepted; emission stops expansion at that level. Resuming it recomputes its automorphisms and expands its descendants with the same canonical rule. Since every deeper accepted path has a unique depth6 ancestor, executing every emitted shard covers the whole target search. The root itself is not counted anew in the resumed `ACCEPTED` vector. The same convention explains the depth10 splitting: the emission run counts through10, and each resumed sub-shard counts strictly deeper nodes. `combine.py` adds these disjoint depth contributions after requiring every sub-shard index exactly once and a completed NONE result.

The print patches for21,22,23 and25 add only a `BIG` line after a node is accepted. They do not alter validity, candidate generation, canonical deletion or recursion. Hence the intended recovered list at a size is the set of accepted nodes at that size in the chosen rerun shards. All shards reaching a target size must be selected; the number and content of emitted classes must then be bound to the accepted counters and to the eventual `classes21` Coq list.

`collect.py` has a real robustness limitation: despite its docstring, it prints and continues after missing, unfinished or ledger-mismatching rerun files; it prints duplicate counts but does not assert zero duplicates or that all required shards succeeded before writing a gzip file. This is not evidence that the committed data is incomplete. It means that the collector's successful exit cannot certify those properties. They must be checked on the actual output and records independently. Likewise `canon.c` supplies canonical forms; it is not itself a validity checker.

The locally parsed committed rerun summaries have the following verified counts. The21 and22 manifests match their recorded shard sets; all accepted vectors have length29 and zero at depth28; every listed verdict is NONE; no repeated shard occurs within a summary.

| Rerun summary | Shards | DONE exit20 lines | Summed accepted target classes |
|---|---:|---:|---|
|big21_shards_rerun.log|172|172|407115,69616,12524,1976,298,6,1 at21–27|
|big22_shards_rerun.log|75|75|69616,12524,1976,298,6,1 at22–27|
|big23_shards_rerun.log|37|0|12524,1976,298,6,1 at23–27|
|big_shards_rerun.log|6|0|298,6,1 at25–27|

The last two are stripped report summaries without shell DONE markers; their NONE reports are still emitted after `run_root` returns. They must not be described as carrying DONE markers. Exact checks are in `rerun_summary_checks.json`. Cross-binding to the full base ledger, gzip data, and compiled-class sources is a separate ongoing audit.

## What the records do and do not prove

The stated105917077857 extension-orbit total, equal to the original paper's count minus11720 root counts, is substantial corroboration. It is not a logical certificate of completeness. Shared nauty and a shared canonical-augmentation framework leave common-mode failure possibilities, and the replication README says the original program was read before the alternative was written. There is no basis to call this a clean-room search. The small nauty-free controls exercise meaningful independent implementations but do not cover the full target run.

The repository discloses that four heavy shards were split and that some chunk files were rebuilt after interrupted workers. The complete sub-shard logs and sub-frontiers are not committed: their reported archive SHA256 values are `46b1b8817481763303fb85f7c9cc3488a9973e5e310eb3604b78fe6a692bb496` and `9bb8355dd209674d739d45021df7c0b5081abe218fe6dfe197860455cf997b43`. The committed `split_batches.tsv` can rederive folded counters; it cannot by itself expose every absent raw process log or establish that the archived executable really executed every candidate. Missing raw logs narrow independent provenance reconstruction; they do not identify an omitted mathematical branch in the inspected algorithm.

On the inspected source, no ordinary completeness gap has been found in the canonical-augmentation mathematics for K4/M28. The substantive remaining evidence questions concern faithful complete execution, recovered-list coverage, and alignment with the exact list whose per-class certificates are proved. The stage2 Coq completeness theorem is for a different orderly-generation method with checked witnesses; it cannot be composed automatically with the actual McKay C logs. Those are different from the unexecuted stage4 plan for eliminating nauty/compiler/search trust using checked witnesses. A decision to accept the census as an external ordinary computer-assisted theorem must state that trust base. It cannot be represented as a locally kernel-proved or independently rerun `CensusL`, and this note does not promote the global upper66 claim or open final review gates.

Source-history check: the pinned `isearch.c` has one returned path-history commit, `c262d3e497df6b924e28ae8a9b33f02b55c3854f` at2026-09-27 16:22:27UTC, an in-progress-run checkpoint; `isearch2.c` similarly has `25d2f1b1b9a85ec98d2297d0537fe5da2423cd21` at2026-09-28 04:12:23UTC. They have not changed subsequently in the returned history. The Oct12 `collect.py` commit independently records the size21 recovery count and uncompressed data SHA256. These historical commitments strengthen source provenance but are not hashes of the as-run executable binaries. Exact responses are in `f07_history.json`.
