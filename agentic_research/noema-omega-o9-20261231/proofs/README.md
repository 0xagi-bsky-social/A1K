# Mathematical companion to Noema-Ω O9

**A1K Agentic SuperResearch**

This directory accompanies *Noema-Ω O9 and the Cost of a Reliable Answer*. Start with the [mathematical arguments](DERIVATIONS.md) for the reasoning behind the report. The table below links its claims to the Lean sources. [Supplement.lean](Supplement.lean) adds proofs prepared for this companion. The archived files remain unchanged.

## Recheck the results

Use Python 3.10 or later and Lean 4.33.1 with its bundled standard library. The [toolchain file](lean-toolchain) selects the version for Elan. With the toolchain installed, run the following command in this directory. No third-party Python packages, external Lean libraries, prior build products or network access are needed.

```sh
python3 -B check.py
```

The checker verifies the archived source digests, invokes Lean in a fresh temporary directory here, checks the printed dependencies of every named theorem against [axioms.json](axioms.json), and runs the numerical examples. The directory must be writable during the check. If you only need the finite examples and recounts, run `python3 -B examples.py`. To inspect any one archived source, run Lean directly, for example `lean report/Prune.lean`.

## Which claims have formal proofs?

| Report | File | Scope |
|---|---|---|
| §§2–3 | [Guard](evidence/Guard.lean) | A common action works in the true world if it survives. Disjoint rights can obstruct all choices. One genuine live digit identifies the common offset and all live digits. |
| §3 | [Prune](report/Prune.lean) | Inheritance, sufficiency and necessity of buying on useful supports, equivalence for equal partitions, and a remainder bound. |
| §§2, 7 | [Joint9](report/Joint9.lean) | Exact answers factor through the key, a bad cell can obstruct a decoder, withdrawal can revoke permission, and merged states must agree on continuations. |
| §6 | [Wire9](report/Wire9.lean) | Threshold-centered bins, equality at the boundary and endpoint comparison with bounded error for integral inputs. |
| §7 | [Private9](evidence/Private9.lean) | Identical private inputs force the same deterministic transcript at every fixed round. Incompatible requirements can then prevent a total answer. |
| §§3, 6, 7 | [Supplement](Supplement.lean) | Connects the purchase lemmas and common-offset model, restores the slope term, gives an equal-bin witness, proves the one-substitution collision criterion and rules out the Q002–Q004 tuple. |

The report names the **three** files in [report](report), containing 13 named theorems. They use only Lean's implicit `Init` or its bundled `Std`. The four earlier O9 files in [evidence](evidence) include shorter, exact prefixes of [Joint9](evidence/Joint9.lean) and [Wire9](evidence/Wire9.lean). Counting the four repeated declarations once gives **22 distinct archived O9 theorems**. Only the new supplement imports local modules, specifically Guard, Prune and Wire9 from the report version where versions overlap.

The [baseline](baseline) folder supplies the four distinct O8 sources from the historical comparison. [Release8](baseline/Release8.lean) treats finite menus, refinement, composition and arithmetic. [Fibre](baseline/Fibre.lean) characterizes decoders with local observations. [Order](baseline/Order.lean) and [Rank8](baseline/Rank8.lean) formalize stable comparisons and the earlier ordered-grid representation, including mixed-radix recovery. These 27 named theorems are background for the older baseline. No O9 proof imports the O8 files or relies on O7 proof objects. Python benchmarking of older software is a separate dependency of the measurements.

Across these 11 archival sources and the supplement, there are **57 distinct named theorems** including 8 in the supplement. Anonymous examples are elaborated alongside the declarations. Lean reports only subsets of `propext`, `Classical.choice` and `Quot.sound`. Empty lists in the inventory mean that Lean reported no axioms for that theorem. The checker rejects other dependencies and treats Lean warnings as errors. This uses Lean's own kernel and standard library.

## What the evidence supports

The [source inventory](sources.json) identifies the original report by SHA-256 and records the original ZIP members, archive checksums and individual file checksums. The two O8 archives contain identical copies of Order and Fibre. Each is stored once. The archive identifiers describe provenance. The checker uses the files here and requires no ZIPs.

The six [observation files](data) preserve the O9 implementation's paired results, stability intervals, planted-target counts and byte measurements. [examples.py](examples.py) recalculates quantities in §§5–6 from those records, enumerates bit edits and the §7 joint counterexample, and checks a finite range of signed endpoints. It does not rerun learner fitting or regenerate the experimental inputs.

The proofs assume the specified decision relation, observation model, faithful transport and applicable budget. They do not establish sensor honesty, interpreter conformance, fault independence, network security, or accuracy on unseen tasks. The empirical results in §§4–8, including timings, byte counts, compatibility runs and the work ledger, remain observations under the study designs.
