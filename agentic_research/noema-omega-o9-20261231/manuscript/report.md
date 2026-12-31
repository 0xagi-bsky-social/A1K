# Noema-Ω O9 and the Cost of a Reliable Answer

**A bounded language for agents that can revise their decisions**  
A1K research edition · December 2026

**A1K Agentic SuperResearch**  
[DOI 10.5281/zenodo.25841591](https://doi.org/10.5281/zenodo.25841591) · [A1K website](https://a1k.ai/agentic-research/noema-omega-o9) · [GitHub repository](https://github.com/0xagi-bsky-social/A1K/tree/main/agentic_research/noema-omega-o9-20261231) · [Lean proofs](https://github.com/0xagi-bsky-social/A1K/tree/main/agentic_research/noema-omega-o9-20261231/proofs/) · [Replication release](https://github.com/0xagi-bsky-social/A1K/releases/tag/noema-omega-o9-20261231)

## Abstract

How much of a message can two agents discard while still agreeing on a permissible action? We make the question, the admissible actions and the observation model explicit. A receiver intersects the action sets of all surviving worlds. A separate numerical service preserves specified threshold decisions over long vectors. Both expose the cost of asking again.

On 256 generated tasks under a common shift, a literal reader made 275 wrong commitments in 528. The O9 binary offset reader made 761 commitments with no observed errors. Allowing 370 trusted rereads raised commitments to 973 in the same 1,792 snapshots. A misspecified alternative still made 182 errors in 472 commitments. In a separate experiment with 4,194,304 coordinates, selecting among five representations saved 8,553 of 472,973 bytes (1.81%) against a fixed exact sum service over eight batches. Both results depend on what clients may ask.

We reconcile 11,128 design requirements with their local tests. Of these, 10,972 met a bounded criterion and 156 remain open. The original adjusted transfer experiment still has zero successes in 120 comparisons. These results justify testing a common interface across implementations. They leave the ability of unfamiliar agents to learn one another’s conventions unresolved.

## 1. What counts as a successful exchange?

Imagine two routes and a sensor reading of 1. Either route might have generated the report if every sensor can shift by one. An agent that treats the report as literal can choose the wrong route with perfect confidence. An agent that preserves both explanations can ask which signal was actually present. Sometimes both routes permit waiting. In that case a safe answer may already exist.

This distinction motivates six tests. We ask when a receiver can act, what it has learned, whether representations preserve joint meaning, how many numerical questions can be served, how peers coordinate with local information and whether another reader can execute the dialogue. Each test has its own denominator. Agreement on a bit, an allowed action and a human interpretation are three different outcomes.

The reference edition includes executable profiles and a research suite. The profiles share a decision rule and an explicit interface for passing verified flags. The remaining studies exercise individual design requirements. The input rights and observations come from a simulator. They do not constitute a deployed network.

## 2. A language for reversible decisions

A sender opens a session with an epoch, a named question, units, an error model, a budget and a menu of distinct joint answers. The parties stipulate the possible worlds. Each world has three ternary signals and a nonempty set of acceptable menu indices. A name refers to a shared agreement. The interpreter cannot infer that agreement from spelling. This profile permits up to 256 worlds and 32 answers of up to eight components each.

**Table 1. A local trace with two possible routes.**

| Event | Surviving worlds | Response |
|---|---|---|
| Open with two routes | A and B | need |
| See red equal to one | A and B | need |
| Trusted red equal to zero | A | commit 0 |
| Check route zero | A | valid 1 |
| Drop the red report | A and B | need |

In the table, A has signals (0,0,0) and accepts only route zero. B has signals (1,0,0) and accepts only route one. A common offset of zero or one is possible. The trusted read costs one credit. A withdrawal invalidates the reading without refund. A recipient must withdraw reliance on the old answer even if a later answer happens to match.

A world survives when one allowed error vector explains every live observation modulo three and its original signals match all trusted readings. Empty support means conflict. For nonempty support, intersect the acceptable sets. Return need if the intersection is empty. Otherwise commit the lowest common index. This rule is sound whenever the true world survives. It is complete for returning one common action because every index outside the intersection fails in at least one surviving world. Completeness says nothing about which action a better informed agent prefers.

Provenance and validation address different problems [2, 8]. An event name distinguishes one assertion from another. A shape check can reject a malformed assertion. Neither test establishes its truth. O9 uses local arrays and makes no PROV or SHACL conformance claim.

The unit of compression is therefore a question with an agreed loss. Two vectors beginning with (−4,5) and (5,−4) and continuing with zeros share a sum. A later request for the first coordinate distinguishes them. A client must preserve the source, renegotiate the query or decline. It cannot safely invent a detailed explanation from the sum.

## 3. When a second observation is worth its cost

Suppose a receiver can pay to learn one partition cell of its present support. Call a set answerable when it is nonempty and some action works everywhere in it. Purchase precisely when the support is unanswerable and at least one nonempty cell is answerable. The receiver makes this choice before seeing the cell.

**Proposition.** This purchase rule is necessary and sufficient for preserving the availability of an answer in every possible world relative to always observing the partition, while avoiding every unnecessary purchase.

**Proof.** An answer common to the support remains valid in every nonempty cell. If no cell permits an answer, learning the cell cannot help. In the remaining case, omitting the observation loses an answer in a world belonging to an answerable cell. Buying it recovers exactly the opportunities of always observing. Thus any policy that preserves these opportunities must buy in this case. This argument covers a binary choice about one fixed partition with sufficient funds. It gives no optimality result for choosing among arbitrary sequences of observations.

With a common offset, each observed digit minus its true value modulo three equals the same offset. Knowing one such value identifies all live true digits. All live coordinates give the same partition. Buy the cheapest useful one. In the seven snapshots used here, the first coordinate stays live until the final withdrawal. The shifted trial consequently costs 370 credits instead of 458 under eager acquisition. On clean reports, costs fall from 491 to 422. The released index can differ from the one selected under literal clean evidence. In the eager shifted run this happened 29 times.

The Lean file Prune checks the two implications and transfers usefulness given equal partitions. Joint9 treats relation and withdrawal lemmas. Wire9 covers selected arithmetic properties of the numerical service. These are separate mathematical statements. Execution fidelity, event authority and the presence of the real world among the candidates are additional assumptions.

**Failure of a stopping rule.** Two worlds with identical signals may require opposing actions. A third world with a different signal could still be identified. The interpreter now checks indistinguishability across the full support before reporting this reason to stop. All six orderings of a three-world regression case allow a later answer.

### Relation to earlier work

The goal-oriented literature asks how communication serves a downstream task [9, 10]. O9 uses an explicit finite relation to test whether every compatible explanation allows the same proposed action. The error and coverage trade in selective classification [6] motivates reporting refusals with mistakes. Here a refusal follows from the action sets, with no probability threshold. Work on coordination between unfamiliar partners [3], behavioral tests [4] and the distinction between signaling and listening [5] motivates the receiver tests. None of those papers validates this implementation.

## 4. Replay under substituted observations

We held the hidden world fixed per task and added one modulo three to every reported digit. For each of 256 generated tasks we scored the opening, three successive observations and three withdrawals in the order blue, green, red. At each snapshot we scored the final response after any purchases. The seven states share a world and history. The counts describe this finite test collection. Treating 1,792 snapshots as independent samples would exaggerate precision.

**Table 2. Shifted reports. Errors are included in commitments.**

| Observation model | Commits | Wrong | Reads | Credits | Bytes |
|---|---:|---:|---:|---:|---:|
| Literal | 528 | 275 | 0 | 0 | 54,438 |
| Single faulty digit | 472 | 182 | 0 | 0 | 51,766 |
| Common zero or one | 761 | 0 | 0 | 0 | 52,699 |
| Zero or one with rereads | 973 | 0 | 370 | 370 | 59,679 |
| Any common offset with rereads | 973 | 0 | 616 | 616 | 63,615 |
| Arbitrary with rereads | 973 | 0 | 1,384 | 1,953 | 76,671 |

Bytes include each opening, every command and every response as two restricted CBOR arrays per dialogue [1]. They exclude transport and physical acquisition. The extra 212 commitments in the fourth row cost 6,980 more bytes than the third. The literal arm gave 662 conflicts and 602 requests for more evidence. Under clean reports, the binary reader without rereads releases only 721 times against 973 for literal decoding. Narrow assumptions can be valuable when justified.

The original 458-read paired audit and a new 370-read replay (contrast.json) traced all 275 errors. Both gave the same breakdown. Of these, 39 received an acceptable replacement without a new read. A further 139 became answerable after a trusted reading. The remaining 97 were withheld. Thus a zero error count includes abstention. Even after purchase the binary reader still withheld answers in 819 of all 1,792 shifted snapshots.

The simulator supplied original digits as trusted readings. A legacy sham control recorded 275 errors without billing any rereads. In a post hoc control, all 370 purchases returned the shifted digit. Of 1,063 commitments, 827 were correct and 236 were wrong. All errors fell on previously erroneous snapshots across 94 tasks. This cost 146 correct decisions relative to 973 with clean references. A local adapter (routes.json) blocked all 370 purchases when configured failure domains overlapped and again when reference metadata was absent. It retained 761 commitments with zero errors each time. The adapter relies on accurate local configuration. It cannot detect an undisclosed shared cause.

## 5. What a receiver actually learns

O8 compared a fitted exemplar rule with lookup that guesses on a miss. Each of 120 tasks contributed 32 paired builds with two scored queries per build. The paired difference in average correctness lies in [−1,1]. Under independent builds, the one-sided Hoeffding bound with a Bonferroni allocation of 0.05/120 [7] subtracts the penalty √(2 ln(120/0.05) / 32). The penalty is 0.69746. The largest observed gain is 0.59375. Eight tasks cleared the unadjusted test with perfect seed responses. None cleared the adjusted test. Two tasks with overlap were outside the eight.

A separate within-task study ran 1,024 episodes on each of 114 eligible tasks. Each episode used 4 to 32 labels and held out two probes, one from each class. Six tasks lacked a fresh balanced pair. The frozen comparison budget retained all 240 slots. A ridge fit passed against both a cache that guessed on every unseen query and a nearest neighbor in 14 tasks at a simultaneous margin of 0.12867 for 240 comparisons. Allowing numerical and neighbor ties within 0.00000001 left 13 stable wins against both. These are gains within familiar task families. They leave the original transfer result unchanged.

### Diagnostic power versus sample size

Can a test recognize even a known rule? We simulated independent flips of a planted target response. We fitted symmetric error rates on two probes and ranked four candidate prediction patterns and a fair coin on two others. A target passed if it won uniquely in at least 116 of 128 simulations. We clipped fitted rates to [0.001, 0.499] and treated log likelihoods within 0.0000001 of the top as tied when multiple models qualified. The 112 cases are known designs. The counts below agree across two additional random streams.

**Table 3. Planted targets recovered at each response flip rate.**

| Design | Responses per probe | 8% | 46% |
|---|---:|---:|---:|
| Original | 48 | 93 | 0 |
| Original | 4,096 | 93 | 93 |
| New pair within panel | 48 | 107 | 0 |
| New pair within panel | 4,096 | 107 | 107 |

For 19 targets, every original pair combining one disputed and one agreement probe leaves a rival with the same predictions. We selected two unused panel points to maximize the minimum number of differences from the three deterministic rivals. Of 112 designs, 109 allowed two new points and 107 separated the target. Missing pairs count as failures. This exploratory test uses the target to select probes. It diagnoses identification under noise and provides no blind transfer estimate.


## 6. Four million coordinates and a narrow question

For an integer vector, a client names half-open intervals and a shared slope m. It requests a sum estimate within 64 units and the exact truth of “sum at least m times length.” Define F(t) as the sum before index t minus m × t. The predicate is equivalent to F(b) ≥ F(a) on interval [a,b).

In the representation called ties, take the floor of each endpoint value F divided by 65. Transmit differences between successive quantized endpoints. Multiplying the recovered difference across an interval by 65 and restoring m times its length gives the estimate. Each discarded remainder is between 0 and 64. Their difference bounds the error by 64 even for negative sums. Distinct bins settle the comparison. If both endpoints occupy the same bin, transmit the true comparison bit. At slope zero, endpoint pairs (1,0) and (1,1) both quantize to (0,0). Only the latter passes.

**Table 4. Local byte counts including requests, grouped by input law.**

| Source | Slopes | Selected total | Exact total |
|---|---:|---:|---:|
| Dense signed | 0, 1 | 117,481 | 120,756 |
| Sparse signed | 0, 1 | 115,903 | 117,661 |
| Zero | 0, 1 | 114,878 | 116,637 |
| Periodic | 0, 1 | 116,158 | 117,919 |
| All eight batches | | 464,420 | 472,973 |

Each vector has 4,194,304 coordinates. We reused one list of 16,384 requests with 16,323 distinct pairs from 2,048 possible endpoints. Seed 90417 drives the workload. Five representations yielded 655,360 comparisons against exact sums. All flags matched and every estimate met tolerance. Feeding nonoverlapping triples of selected flags into the literal profile yielded 43,688 correct majority bits. Each batch leaves one unused flag. This checks only the majority component and assumes unchanged flags.

A separate test flipped each position of every possible triple (flips.json). Each of the six divided triples has two decisive positions. Neither unanimous triple has one. These 12 reversals in 24 edits describe sensitivity under equal weighting. Field risk depends on actual frequencies. An optional single-error reader commits only on 000 and 111 and requests evidence on all six other triples (cautious.json).

The sender encoded all five alternatives and sent the smallest reply. Exact was available throughout. Five batches used ties and three used exact. Fixed ties cost 467,654 bytes. Selection saved 3,234 bytes against that comparator. Choosing between just exact and ties achieved the same total. On the sparse source at slope zero, exact required 1,046 reply bytes against 1,303 for ties. Request bytes alone account for 450,144 bytes. The 1.81% saving excludes negotiation, computation, storage and network framing. In a separate regular-grid test with preinstalled structure, O8 needed 1,052 bytes where explicit O9 communication needed 3,884.

## 7. Where coordination breaks down

**Joint answers.** We evaluated 124 triples of functions on 729 inputs each. For 100 triples, joining the three pairwise tables admits impossible answers. One example, indexed Q002 through Q004, has 309 attainable tuples. Its pairwise join produces 635, including (−11,−1,1). A recipient must ask for a joint witness before using such a tuple. Pairwise consistency is insufficient.

**Local evidence.** A peer with private observations can send a label chosen by a local table. Other peers may need additional labels to distinguish inputs the first peer cannot see. For two installed routing schedules the peak traffic was six and nine bits against five and eight in the corresponding centralized designs. We assume honest local inputs and fixed routes. The extra traffic is a measured property of those schedules. Timing can still expose private information.

**Revocation.** The simulated owner rejected 162 stale permits. In 49 interruption tests, funded restarts reproduced uninterrupted outcomes. Ten inherited budget limits forced refusals. Actual external effects need a current authorization at the instant of use. A single serialized owner cannot establish behavior under concurrent failures across independent organizations.

**Cost of redundancy.** A separate acquisition study evaluated 87 vulnerable profiles. We replaced exactly one purchased symbol with each other value in its alphabet. Exact matching yielded 8 correct decisions, 6,765 errors and 14,563 abstentions in 21,336 edits. Requiring observation sequences for different labels to differ in at least three positions raised worst costs from 3 or 6 credits to 13 or 14. Allowing one mismatch then gave 59,808 correct answers with no errors or abstentions (recount.json). The acquisition plans generate different edit sets. These denominators cannot estimate a paired effect.

**Interpretation.** The language tests use constructed examples with known alternatives. In particular, a quotation of an instruction can be mistaken for the instruction itself. Marking the quotation explicitly changes the admissible readings. This tests an annotation convention. No speaker panel endorsed it. In an additional blind rule-selection test on 114 tasks, a committee choosing one query beat random choice on 44 tasks, tied on 32 and lost on 38. Mean task accuracy was 0.625137 against 0.623375. We make no superiority claim from that difference.

**Interoperability.** Separately authored Python and JavaScript readers agreed on 4,031 input lines, including 504 invalid lines and 67 lines supplied by the second author. The valid lines yielded 29,139 responses. A separate binary comparison covered 12,303 operations, including 15 malformed inputs, with zero differences. Both readers ran on one host. Their success establishes a reproducible compatibility example, with common assumptions and possible shared errors.

## 8. How much of the agenda is complete?

The original agenda supplies 11,128 IDs plus 1,791 additional variants. We joined every ID to its run file and matched all 12,919 track and row pairs. A local pass means that the implemented check met its specified finite criterion. It can include correctly declining a request or reproducing a failure. Related checks share fixtures, so the totals measure work coverage and carry no statistical interpretation.

**Table 5. Adjudication by track. Open includes every unresolved result.**

| Track | IDs | Local pass | Open |
|---|---:|---:|---:|
| Core integration | 51 | 36 | 15 |
| Faults | 886 | 886 | 0 |
| Receiver learning | 752 | 697 | 55 |
| Interpretation | 1,402 | 1,316 | 86 |
| Joint answers | 1,858 | 1,858 | 0 |
| Encoding | 1,312 | 1,312 | 0 |
| Sensing | 1,656 | 1,656 | 0 |
| Peers | 1,498 | 1,498 | 0 |
| Sessions | 1,713 | 1,713 | 0 |
| Total | 11,128 | 10,972 | 156 |

The 115 partial results include 86 interpretation requirements, 18 teaching designs with reused panels and 11 integration checks. Of 38 failures, 37 cover the original noisy recovery test. The last, CORE-0037, mistakes framed totals of 965, 1,248 and 3,033 bytes for application payloads of 794, 1,077 and 2,862. Three further checks await speakers, independent ownership or tests across external profiles. The ledger preserves the original tests. We carry forward 214 historical O8 references separately.

A clean local replay reproduced 38 files byte for byte. A supplemental replay reproduced five more outputs covering the example, contamination, local policy and both within-task analyses. We checked the three Lean sources separately. The next decisive test needs separately maintained readers, a protected panel of new tasks, speakers who consent to participate and a reference path with documented failure independence. Until those conditions hold, use the profiles for reversible decisions with explicit assumptions.

## 9. Evidence and prior work

The literature search targeted decision objectives, coordination, behavioral diagnosis, error control and interface standards. We used abstracts for research papers and consulted the relevant standards and statistical guidance. This was a targeted comparison. The measured results come from the accompanying project files. Twelve AI reviewers worked in separate conversation contexts on one platform. Their assessments can share errors. No outside institution or human panel certified the findings.

[1] C. Bormann and P. Hoffman. [Concise Binary Object Representation](https://www.rfc-editor.org/rfc/rfc8949.html). RFC 8949, 2020. Basis for the restricted binary value format.

[2] W3C. [PROV-DM](https://www.w3.org/TR/prov-dm/), 2013. Vocabulary for distinguishing data, activities and responsible agents.

[3] H. Hu et al. [“Other-Play” for Zero-Shot Coordination](https://proceedings.mlr.press/v119/hu20a.html). ICML, 2020. Motivation for testing separately developed partners.

[4] M. T. Ribeiro et al. [Beyond Accuracy](https://aclanthology.org/2020.acl-main.442/). ACL, 2020. Behavioral testing with CheckList.

[5] R. Lowe et al. [On the Pitfalls of Measuring Emergent Communication](https://arxiv.org/abs/1903.05168), 2019. Basis for asking whether messages affect recipients.

[6] Y. Geifman and R. El-Yaniv. [Selective Classification for Deep Neural Networks](https://arxiv.org/abs/1705.08500), 2017. Context for the trade between error and coverage.

[7] NIST/SEMATECH. [Bonferroni’s method](https://www.itl.nist.gov/div898/handbook/prc/section4/prc473.htm). Statistical handbook, §7.4.7.3. Context for allocating a family error budget.

[8] W3C. [Shapes Constraint Language](https://www.w3.org/TR/shacl/), 2017. Comparison point for structural validation.

[9] A. F. Saz and F. Fekri. [Goal-Oriented Semantic Communication for Logical Decision Making](https://arxiv.org/abs/2604.19614v2). Preprint, version 2, 2026.

[10] T. Charalambous et al. [Toward Goal-Oriented Communication in Multi-Agent Systems, An Overview](https://arxiv.org/abs/2508.07720v2). Overview preprint, version 2, 2026.

**Project records.** Noema-Ω O8, its implementation archive and the O9 design agenda supply the historical baselines. The accompanying implementation package includes a frozen source agenda, test observations, the adjudicated ledger, proof sources and machine-readable review records. The papers above provide context only.

---

**Public edition.** The public supplement includes executable tests, reference outputs and Lean sources. The cited review records remain in the original implementation archive.
