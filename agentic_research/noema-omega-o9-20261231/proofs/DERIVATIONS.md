# Proofs and calculations for the O9 report

**A1K Agentic SuperResearch**

The section numbers follow *Noema-Ω O9 and the Cost of a Reliable Answer*. The proofs below give the assumptions and intermediate steps behind the report. The [companion guide](README.md) identifies the parts checked in Lean. The derivation of the probability bound in §5 is a mathematical argument on paper.

## §2. A safe answer and a reason to withhold it

Let S be the worlds compatible with all live evidence, M the finite menu, and D(w) the set of indices permitted at world w. For nonempty S write

$$I(S) = \{a \in M \mid \forall w\in S,\ a\in D(w)\}.$$

A commitment chooses the least element of I(S) when this set is nonempty. If the actual world is in S, the definition immediately implies that the action is permitted in that world. Conversely, for any menu index outside I(S) there is a surviving world that rejects it. An empty intersection therefore rules out every single safe choice. Empty support has its own conflict response because no compatible world witnesses the evidence. This distinction avoids releasing an action by vacuous truth.

Any nonempty refinement T of S satisfies I(S) ⊆ I(T). Dropping constraints has the reverse effect, so the receiver must check the earlier action again. A new rejecting world suffices to invalidate it. Even if it remains permissible, a separate protocol may require a fresh authorization for the current revision.

For exact decoding through a key K, if f(w) = d(K(w)) then equal keys imply equal outputs by substitution. Thus a sum alone cannot answer the question about the first coordinate of (−4, 5) and (5, −4). Both sums equal 1 while the first coordinates differ. The same substitution argument applies to a deterministic resume state when a common continuation is supplied.

## §3. When a read is necessary

Write C(S) for the statement that S is nonempty and I(S) is nonempty. A fixed observation partitions S into cells F(w) containing w. A policy decides whether to buy before seeing the cell. Let B denote that decision. The policy can answer at w exactly when

$$C(S) \lor (B \land C(F(w))).$$

The always-buy policy can answer precisely when C(F(w)) holds. A common permission on S remains common in F(w), so the first expression implies the second for every surviving w. To see when the reverse implication holds, suppose C(F(w)) holds but C(S) fails. The only way to retain this answer is to buy. Such a witness w exists exactly on the useful supports, where C(S) fails and some nonempty cell permits an answer. Buying on every such support is therefore necessary and sufficient for preservation. Refusing every other purchase minimizes the purchase indicator pointwise. This is a one-partition result with sufficient funds. It preserves availability even when the selected indices differ.

For common shifts write yⱼ ≡ xⱼ(w) + δ(w) modulo 3 on live coordinates j. If two surviving worlds agree on one true live digit, their offsets agree modulo 3 and hence agree as members of {0, 1, 2}. Subtracting the offset from every report then makes all live digits agree. Therefore equality of the digit at any one live coordinate induces the same partition as equality at any other. This applies also to offsets restricted to {0, 1}. If a read is useful, the least expensive live coordinate is optimal among these equivalent choices. A false reference value can exclude the true world.

Two worlds requiring disjoint actions may share every observable digit. If another world has a distinguishable digit, its cell may still be answerable. Hence a single indistinguishable pair is insufficient grounds to stop purchasing. If every surviving world has the same full signal vector, any further observation of those true digits gives only the original cell.

## §4. What the replay counts mean

The 256 tasks contribute seven snapshots each, giving 1,792 observations per arm. The trusted binary arm gains 973 − 761 = 212 commitments at 59,679 − 52,699 = 6,980 additional bytes. It withholds 1,792 − 973 = 819 answers. The paired breakdown 39 + 139 + 97 = 275 counts the earlier errors, including withheld replacements. It is a different denominator from all snapshots. No independence across the seven snapshots is assumed.

## §5. A simultaneous lower bound for paired gains

For one task and build i let the two methods have correct counts Aᵢ and Bᵢ on two queries. Define Xᵢ = (Aᵢ − Bᵢ)/2. Then −1 ≤ Xᵢ ≤ 1. Pairing and averaging occur inside each build. The independent units assumed for this bound are builds or, in the second experiment, episodes.

Here is a derivation of the one-sided Hoeffding bound in this setting. For a bounded variable X in [−1, 1] put

$$g(t)=\log \mathbb E\exp(t(X-\mathbb E X)).$$

We have g(0) = g′(0) = 0. Boundedness allows differentiation under the expectation. Differentiating twice gives the variance of X under weights proportional to exp(tX). Under any such weights, the second moment is at most 1 and the squared mean is nonnegative. Thus g″(t) ≤ 1. Integrating twice gives g(t) ≤ t²/2 for t ≥ 0.

Let μ be the average of the n individual expectations. By independence the exponential moment of the centered sum is at most exp(nt²/2). Markov's inequality applied to its exponential gives

$$\Pr(\bar X-\mu\ge r)\le \exp(-ntr+nt^2/2).$$

Taking t = r gives exp(−nr²/2). A union bound over m comparisons gives a simultaneous lower bound μ ≥ X̄ − r with coverage at least 1 − α when

$$r=\sqrt{2\log(m/\alpha)/n}.$$

The union bound requires no independence across comparisons. The guarantee assumes the specified sampling and comparison family. It cannot justify transfer to unobserved task families or post hoc model selection.

| Design | n | m | α | Penalty | Minimum net correct queries for strictly positive lower bound |
|---|---:|---:|---:|---:|---:|
| Original, unadjusted | 32 | 1 | 0.05 | 0.43270460 | 28 |
| Original, adjusted | 32 | 120 | 0.05 | 0.69746075 | 45 |
| Within task, adjusted | 1,024 | 240 | 0.05 | 0.12866784 | 264 |

The last column is floor(2nr) + 1. The largest original gain was 38/64 = 0.59375, below the adjusted penalty even before applying the separate perfect-seed criterion. In the within-task study the budget retains all 240 slots despite six ineligible tasks. A stable win against both controls requires the lower endpoint of the ridge correct-count range to exceed both controls' upper counts by at least 264. The data give 14 nominal and 13 stable wins.

When two prediction patterns coincide on both held-out probes, a common flip rate gives the same distribution there. More samples on those probes alone cannot distinguish the patterns under that common model. Separately fitted rates can produce different scores. This fact by itself does not force a particular simulated recovery count. Choosing probes with knowledge of the target is a diagnostic design.

## §6. Preserving an inclusive threshold

Let P(t) be the sum strictly before t and F(t) = P(t) − mt. For [a,b) set x = F(a), y = F(b), and T = m(b−a). The true sum is y − x + T, so it reaches T exactly when x ≤ y.

For any nonnegative integer tolerance e, write x = (e+1)qₓ + rₓ and likewise for y, using floor division. Both remainders lie in [0,e], also for negative inputs. Thus

$$S-\widehat S = r_y-r_x,\qquad \widehat S=(e+1)(q_y-q_x)+T.$$

The absolute error is at most e. Different quotients decide the order, since the largest remainder is smaller than the bin width. Equal quotients require the comparison of remainders, equivalently the true comparison bit. With e = 64 the pairs (1,0) and (1,1) give the same bins and opposite decisions. The flag must be carried separately from the estimate.

All five representations in Table 4 preserve the stated information under correct decoding.

* **Exact** transmits successive differences of F. Summing them telescopes to F(b) − F(a).
* **Forest** transmits exact differences on a spanning forest of the requested endpoint graph. Signed sums along its paths telescope. The undetermined additive constant in each component cancels for every requested edge.
* **Ties** uses successive differences of the quotients. The same telescoping argument recovers the quotient difference. A bit resolves each equal-bin comparison.
* **Negative** sends the indices of failed equal-bin comparisons. Taking the complement among the tied cases reconstructs the same flags.
* **Direct** writes the detrended interval sum as (2e+1)k + r with 0 ≤ r ≤ 2e. The sign is nonnegative exactly when k ≥ 0. Replacing r by e incurs error at most e.

Selecting the shortest of valid encodings cannot exceed the cost of an available fixed alternative when all share a request and charges include the mode. The recorded request subtotal is 450,144 bytes. The full totals are 472,973 for exact, 467,654 for ties, and 464,420 for selection. Savings against exact are 8,553 / 472,973 ≈ 1.81%. These are workload-specific. Testing five modes on 8 × 16,384 requests gives 655,360 comparisons. Each batch yields floor(16,384 / 3) = 5,461 complete triples, or 43,688 altogether.

A unanimous triple retains its majority after any one edit. In a divided triple, flipping either majority position changes the result. Flipping the minority position does not. Six divided triples therefore give 12 reversals among the 24 directed one-bit edits. Conversely, for any observed divided triple, both the unchanged source and a source with opposite majority lie within one edit. Under an at-most-one-error model only the two unanimous observations permit a guaranteed majority.

## §7. Joint answers, private views and redundancy

For the three linear forms in Q002–Q004 set

$$u=a+2b+3c+3d+2e+f,\quad v=a-b+c-d+e-f,\quad w=a+b+c-d-e-f.$$

The following inputs witness the required pairs separately.

| Input (a,b,c,d,e,f) | (u,v,w) | Matched pair |
|---|---|---|
| (−1,−1,−1,−1,−1,0) | (−11,−1,−1) | u,v |
| (0,−1,−1,−1,−1,−1) | (−11,1,1) | u,w |
| (−1,0,−1,−1,−1,−1) | (−10,−1,1) | v,w |

Yet v + w = 2(a+c−d−f). If v = −1 and w = 1 then a+c = d+f. Modulo 2 we have u ≡ a+c+d+f ≡ 0, which excludes −11. This impossibility holds over all integers. Enumerating the 729 signed ternary inputs gives 309 tuples and a pairwise join of 635. The broader 100-of-124 tally is an experimental enumeration.

If two runs have identical local observations for both participants, they start with the same log and every deterministic update receives equal inputs. Induction gives identical logs after any fixed number of steps. Disjoint output rights then rule out a uniformly safe deterministic answer using those views alone. This obstruction gives no particular six- or nine-bit bound for the installed schedules.

For a fixed display and a fixed bundle, use Hamming distance, the number of positions where two report words differ. Two words within one substitution of the same receipt differ from one another in at most two positions. Conversely, at distance zero or one take either word as the receipt. At distance two, change one differing position of the first word to the second word's symbol. The resulting receipt is one substitution from each. Every chosen symbol belongs to its coordinate's alphabet.

Thus all labels can be recovered under **at most one** substitution exactly when every differently labeled pair is at distance at least three. In that case all candidates within one of an admissible receipt have the same label, and the true candidate exists by the model. The enumeration of 59,808 edits covers **exactly one** change to the protected plans. Cost minima pertain to the available bundles with their stated prices. Different plans generate different edit sets.

## §8. Scope of the ledger

The count identities are 10,972 + 156 = 11,128, 115 + 38 + 3 = 156, and 11,128 + 1,791 = 12,919. Each is an accounting reconciliation. Neither these identities nor the proofs above establish that a particular software run met a criterion. The run records support that separate judgment.
