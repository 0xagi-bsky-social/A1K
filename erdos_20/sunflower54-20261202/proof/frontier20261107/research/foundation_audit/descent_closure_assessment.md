# Descent21 source closure and census-to-class alignment

7 November 2026. Read-only foundation research, not a final review. No Coq build, certificate evaluation, or large census rerun was performed by this investigator.

## Finding

The pinned generic descent has no additional mathematical premise beyond `IotaAtMost 4 27` and `CensusL classes21 21`. The former follows from the latter by the separate `CensusIota.iota_of_census` theorem without circular use of descent. The exact generic source supports the intended consequence: for a simple SF4 family with more than54 members, **every actual member has at most20 disjoint members**. It does not require MeetingBound56.

The present source scan covers the entire repository import closure of `Link21Certs` and `CensusIota`: 690 modules, including656 generated shards and34 other modules, comprising348,028,444 bytes. Every Git blob SHA1 matches the independently pinned recursive tree. The import graph is acyclic and complete. After removing Coq comments, no Axiom, Admitted, Parameter, admit, Abort, native_compute, or no-check command was found. `ALWZ.v` is outside this closure; comments in imported modules mentioning its separate axiom do not import it. Standard Coq dependencies are List, Arith, NArith, ZArith, Lia, Bool, FMapPositive, FinFun, PeanoNat, Permutation and Wf_nat.

The exact scan and all per-file SHA256/blob commitments are in `descent_full_source_closure_scan.json`; the read-only scanner is `scan_descent_source_closure.py`. This is a source-closure observation, not a local kernel-check claim.

## Definitions, constants, and noncircularity

`Sunflower.v:35–68` uses exactly4 distinct points per member, distinct members up to set equality, and three distinct members with equal pairwise intersection; the core may be empty. There is no ambient support cutoff. Finite families over another ground set can be injected into the naturals without changing these properties.

`LinkCombine.v:38–41` defines LinkDescent for every actual R, not only a maximum anchor. In `Link23.v:1780–1800`, descent_of_censusL chooses a member R0 maximizing the number of disjoint members. If the originally supplied R has at least21 disjoint members, R0 does too. Its disjoint subfamily is uniform, distinct, intersecting and sunflower-free, so CensusL supplies a covered class. The checked-class theorem and the transport theorem then apply to R0. The maximization premise is discharged inside the generic proof.

`Link23.v:1492–1546` makes the LP target strictly `54−|D|` for the number of members in Others, where Others omits the actual anchor R from its closed meeting neighborhood. The proved identity `|Others|+1=|Meeting|` converts the strict LP inequality to `|F|≤54`. Thus the target is neither55 nor53, and no open-neighborhood/closed-neighborhood off-by-one appears. The row-soundness proof receives the ordinary sunflower-free hypotheses, the internally selected maximum anchor, and H27. The argument does not invoke a universal rank4 upper bound as a premise.

`Link23.v:1616–1714` transports by mutually inverse natural-number bijections and set-family equality; it rebuilds the family with the literal canonical class and preserves cardinality, simplicity, uniformity, sunflower-freeness and maximum-anchor status. `CensusL`, at1775–1778, is the full coverage statement for all intersecting SF4 families of size at least21, not merely exact size21. `CheckedClass` at1751–1752 is a conjunction of class uniformity, set-distinctness and existence of an accepted Boolean certificate; it is proved independently of H27. H27 is required only when applying the certificate's semantic soundness.

`CensusIota.v:25–36` proves H27 from CensusL by the fact that every listed class has length at most27, equality of covered-family lengths, and class set-distinctness. The proof extracts only the set-distinctness component of CheckedClass; it does not use the semantic descent theorem or assume H27. This removes a possible apparent circularity.

## Literal census binding and generation

The parent investigator's `coq_class_binding_check.json` is PASS: all491,536 census families occur exactly once among656 literal generated class arrays, with exact size counts407115,69616,12524,1976,298,6,1. The three combining definitions are exact expected concatenations. Its source archive had1671 files individually bound to the pinned Git tree. This is distinct from the archive investigator's `class_bindings_check.json`, which binds the class gzip lists to the census ledger and rerun counts.

The inspected converter agrees with those literal semantics. `linkcert.py` reads the hexadecimal masks in file order; `link23_coq.py:252–254` sorts each member's points but preserves member order. `lpconvert` associates each tree id k with that exact family. `lpshards` sorts by k, rejects duplicate ids, and emits the literal D arrays. `lpcombine.py` concatenates all lower-size shards with the already combined larger-size list. The converter and statement baseline have no committed digest that by itself proves whole-list equivalence; the parent's direct comparison supplies that missing check.

A provenance caveat in the generator is now immaterial to literal array binding: `lpconvert` returns early if an output path exists, without authenticating that existing file, and its log includes such entries. Logs alone therefore would not have proved correspondence. Direct class-array comparison does, while validity of the attached certificates remains the separate computational/kernel-check obligation.

## Relation of the October build evidence to the pinned source

The upstream `docs/ladder/lpcert_port_audit` records October13–15 builds, assumption audits and per-module coqchk results. These are inspectable author-run records, not locally rerun checks. The parent supplied the five commits touching coq after October15. Their full diffs were independently examined here. The only changed files in the690-module descent closure are Intersecting.v and IotaRate.v. Reversing those exact patches against the pinned current files succeeds, and the noncomment normalized source is identical before and after. Functional edits are confined to SubstitutionFree.v and SubstitutionRate.v outside the closure; Palvolgyi.v and Sharp.v are also outside it. See `descent_postaudit_history_check.json` for commit ids and normalized hashes.

The newest source head is still daee186ad4f28b7ee6006cdca1749c5b76534dad, dated November2. This targeted check found no later correction or source change. Its history conclusion is scoped to the parent's retrieved complete coq-path history, whose supplied diffs were checked; this investigator did not independently repeat that pagination.

## Assurance assessment

There is an inspectable ordinary computer-assisted proof route: canonical augmentation with the source-level completeness argument, completed ledger and count checks, recovered class lists bound to that ledger, exact binding to the formal class arrays, the generic model and soundness proof, and upstream build/coqchk records for the certificates. The earlier claim that the class lists were disconnected from the formal theorem is no longer an unresolved data-binding issue after the direct check.

`CensusL` remains an explicit premise of the Coq theorem; there is no Coq proof of the full census enumeration. Calling the ordinary census an imported computer-assisted theorem therefore retains trust in the search implementation, nauty/compiler/execution and ledger provenance, comparable in kind to the published H27 search. It is not a bare mathematical conjecture solely because the author distinguishes VALIDATED from PROVEN in certificate terminology. Conversely, source inspection and author-run logs do not equal a fresh local kernel replay of656 certificate shards or a search rerun. Those are precise assurance limits, not newly discovered counterexamples or missing mathematical inequalities. No unconditional rank4 theorem is promoted by this note.
