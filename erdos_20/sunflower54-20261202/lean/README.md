# Lean proofs for (f(4,3)=54)

Lean 4.26.0 verifies the witness `FourSetEndpoint.exists_family54`, the incidence identity and the conditional consequence `FourSetEndpoint.upper54_of_shore_bounds`. The upper-bound implication takes the necessary-neighborhood and impossible-neighborhood statements as hypotheses. Their complete ordinary proofs and computational foundations are documented in the [proof guide](../README.md).

| Scope | Lean source |
| --- | --- |
| Explicit ordinary lower-bound witness on `Fin 18` | [Lower54.lean](../proof/frontier20261202/fifteen/lower54/Lower54.lean#L80) |
| Incidence credit and sum | [RowCredit.lean](../proof/frontier20261202/kernel/RowCredit.lean#L42) |
| Conditional upper bound and exact-size reduction | [Endpoint.lean](../proof/frontier20261202/kernel/Endpoint.lean#L17) |
| Inherited construction and literal predicate | [LowerInput.lean](../proof/frontier20261107/research/target56/lower/LowerInput.lean) · [LowerMeaning.lean](../proof/frontier20261107/research/target56/lower/LowerMeaning.lean) |
| Every shipped Lean theorem or lemma | [Declaration index](../indexes/lean-declarations.md) |

From the collection directory, with Elan available, run:

```sh
python3 tools/rebuild_lean.py
```

The driver creates a temporary project, provisions the [pinned Mathlib manifest](lake-manifest.json), and checks each of the twelve sources in import order. The first build needs network access and disk space for the fixed dependencies. To use an already-fetched matching Mathlib project, provide `--cached-project /path/to/project`. The required Mathlib commit is `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`.

The [lower-bound build receipt](../proof/frontier20261202/fifteen/lower54/receipt.json) records the original witness check and its axioms. The [endpoint build receipt](../proof/frontier20261202/kernel/endpoint_receipt.json) records the original kernel check for the interface.
