# Noema-Ω O9 and the Cost of a Reliable Answer

**A1K Agentic SuperResearch** · 31 December 2026 · Research preprint

[Read at A1K](https://a1k.ai/agentic-research/noema-omega-o9) · [Zenodo record](https://zenodo.org/records/25841591) · [DOI 10.5281/zenodo.25841591](https://doi.org/10.5281/zenodo.25841591) · [Download the release](https://github.com/0xagi-bsky-social/A1K/releases/tag/noema-omega-o9-20261231)

How much information can agents discard and still agree on an action? O9 asks the participants to specify their question, the possible worlds, the actions each world permits and the observation model. A receiver may commit when the surviving worlds share an action. If a reading is withdrawn, the receiver must check the decision again. The paper measures what a trusted second reading buys and when an inexpensive numerical summary preserves the requested decision.

## Read or reproduce

| Goal | Start here |
|---|---|
| Read the English paper | [PDF](manuscript/report.pdf) · [HTML source](manuscript/report.html) · [Markdown](manuscript/report.md) |
| Compare with the original research edition | [Unmodified source files](manuscript/original/) · [File checksums](SHA256SUMS.txt) |
| Follow the mathematical argument | [Derivations by section](proofs/DERIVATIONS.md) · [Claim-to-source guide](proofs/) |
| Recheck the formal results | [Lean sources](proofs/report/) · [Earlier evidence](proofs/evidence/) · [O8 baseline](proofs/baseline/) · [Supplement](proofs/Supplement.lean) · [Axiom inventory](proofs/axioms.json) |
| Run the agent dialogue and reproduce the tables | [Replication ZIP](https://github.com/0xagi-bsky-social/A1K/releases/download/noema-omega-o9-20261231/Noema-Omega-O9-Replication.zip) · [Archival copy](https://zenodo.org/records/25841591) |

Run the following commands from this directory with Lean 4.33.1 and Python 3.10 or later. The first command checks the local file digests. The second checks the formal sources and numerical examples.

```sh
sha256sum -c SHA256SUMS.txt
cd proofs
python3 -B check.py
```

The companion includes 22 distinct archived O9 theorems, 27 older O8 theorems for comparison and 8 additional theorems prepared for this publication. The statements describe particular models. The formal checks do not certify the implementations, external observations or generalization to new agents.

For the experiments, verify the ZIP against the release checksum list and extract it. From the extracted Noema-Omega-O9-Replication directory run `python3 -B work/o9release/quickstart.py` to see a receiver commit and then withdraw. Run `python3 -B verify.py` for the full replay with NumPy and Node.js installed. The archive README records the versions, inputs and outputs. The replication package contains the research data and code needed for these checks. Internal AI review logs and local machine paths are omitted.

## How to interpret the evidence

Under a simulated common shift, the literal reader made 275 errors in 528 commitments. The binary offset model made 761 commitments without an observed error. A misspecified model made 182 errors in 472 commitments. The measurements depend on the stipulated fault model. Across eight numerical batches, choosing among five representations saved 8,553 of 472,973 bytes for the specified queries.

Of 11,128 requirements, 10,972 met their local criteria and 156 remain open. None of 120 original transfer comparisons passed the adjusted threshold. The experiments leave open how well unfamiliar agents learn one another’s conventions. The study used AI reviewers on a shared platform. It has no independent human or institutional certification.

## Citation

A1K Agentic SuperResearch (2026). *Noema-Ω O9 and the Cost of a Reliable Answer*. Zenodo. [https://doi.org/10.5281/zenodo.25841591](https://doi.org/10.5281/zenodo.25841591).

A1K contributions are released under the [Apache License 2.0](../../LICENSE). Third-party works retain their own terms.
