# When does learning a rule transfer to unseen words?

This supplement addresses two limits of the grammar notes. The interaction model in [Note 01](MPI-Grammar.tex) has free coefficients at each word. A lower interaction order changes logarithmic factors there. The independent fits in [Note 02](MPI-Compute.tex) test a FLOP ledger with fixed work per key. This experiment changes the hypotheses inside each word and measures adaptation after shared training.

**Without a supplied rule**, [verified online learning](MPI-Verified-Learning.md) gives a tight $\Theta(\min\{m,ds\log s\})$ worst-case excess in a paid feedback contract. The [price and reuse comparison](#label-price-and-reuse) below measures when the shared model pays for itself.

## A polynomial acquisition gap on exactly the same target

Take a nontrivial finite group $G$, an alphabet of size $d$, and an unknown element $A_i$ for each letter. A query returns the whole value

$$
F(i_1\cdots i_n)=A_{i_n}\cdots A_{i_1}.
$$

Charge one per query, including preparation, with free local operations as in Note 01. Require exact outputs. Draw independent words from its nonarithmetic grammar.

**Known composition rule.** The optimal worst-case expected number of queries tends to $d$. Query each one-letter word once and multiply to answer everything else. Even with one-letter queries forbidden, a fixed two-letter prefix $v$ suffices. Query $F(v)$ and $F(vi)$ for each letter. Right cancellation gives $A_i=F(vi)F(v)^{-1}$ in $d+1$ queries.

For the converse, draw the $d$ elements independently and uniformly. With probability tending to one the stream contains every singleton, since each has positive probability. On such a stream all $|G|^d$ assignments require different outputs. For fixed coins the query transcripts form a prefix code over $G$. If transcript lengths are $l_i$, the tree bound $\sum_i |G|^{-l_i}\le1$ and convexity give mean length at least $d$. Average over streams and coins, then bound the worst case by the average. Exactness permits fixing coins outside a null set common to these finitely many assignments.

**Unknown state bound.** Require one program to work for every finite-state word function, with no state bound supplied. Run it on the same compositional target. For any unqueried requested word, a finite prefix recognizer can change exactly that word's answer. The product with the original finite automaton is still finite-state. All queried answers are unchanged. Hence an exact solver must query every distinct requested word, even when the actual target is the constant identity. The same argument holds almost surely by countability of the single-word changes. Caching attains the bound. The expected number of distinct words is $\Theta(m^\alpha)$ by Note 01.

The polynomial gap comes from the promise of a rule and the requirement of exact correctness over the larger class. The argument does not establish that an unrestricted solver can infer that promise from a finite sample. Scalar operations to multiply matrices would be additional charges.

## Shared learning experiment

Use three letters and five states. Each seed samples three permutation matrices and a common initialization near the identity. A recurrent linear network learns three dense $5\times5$ matrices by full-batch gradient descent on half squared matrix error. Training words and all 512 test words are disjoint. Test lengths are 7–9. There are 24 independent seeds. The first panel uses all 39 words of lengths 1–3. A follow-up removes the three singleton labels. Each panel pairs initialization, test words, labels and support data across schedules. The two panels use different random draws for their test sets.

The verifier compares all five column argmaxes with the hidden permutation. One error fails the whole word. After a miss, the solver receives eight labeled mixtures with orthonormal input rows. Only that word's output matrix is adapted at step size 0.25. It is discarded after verification. The verifier returns one bit per attempt. All runs reached exact output. A hard cap of 64 updates would fail the run instead of discarding a task.

## Label price and reuse

![Break-even label price against direct fallback](../results/shared_prices.svg)

**The crossover depends on the price of information.** The 128-update model saves 3,245 support rows per 512-word stream without singleton training labels and 4,096 with them. Relative to skipping the dense path and using the zero adapter, the trained models spend an extra 539,376 and 441,424 online FLOPs per stream. If verification and labels are free, no amount of reuse repays that difference. At **200 FLOPs per row**, pricing each training matrix at five rows, the shared model first wins at **60** and **18** complete streams respectively.

The support batch effectively reveals the target $T$. For a $5\times8$ matrix of inputs with $XX^\top=I$, the eight labeled examples give $Y=TX$ and hence $YX^\top=T$. One step from zero gives $T/4$, enough for all five argmaxes. We charge a support batch once on a miss, including when it is used for multiple steps.

| Training words | Training FLOPs $B$ | Online FLOPs $F$ | Support rows $R$ | Verifier calls $C$ |
|---|---:|---:|---:|---:|
| 36 at lengths 2–3 | 6,499,200 | 995,056.25 | 851 | 622 |
| 39 at lengths 1–3 | 6,518,400 | 897,104.17 | 0 | 512 |
| Direct zero fallback | 0 | 455,680 | 4,096 | 1,024 |

The online columns are means per stream over 24 seeds or the analytic direct-zero cost. With $n$ training matrices priced at $\tau$ each, $h$ streams per model, price $p$ per support example and price $v$ per check, all in FLOP equivalents, compare

$
J_T=B+n\tau+h(F+Rp+Cv),\qquad J_0=h(455680+4096p+1024v).
$

The plot sets $\tau=gp$. When $4096-R-ng/h>0$, the trained policy wins above

$
p_*(h)=\frac{F-455680+B/h+(C-1024)v}{4096-R-ng/h}.
$

For an independent training price, add $n\tau/h$ to the numerator and omit $ng/h$ in the denominator. A nonpositive denominator calls for direct bill comparison. Five columns per labeled matrix motivate $g=5$ as a price scenario. The data do not identify an exchange price. Both strategies use the same first-check protocol. If a caller may bypass the known bad first guess, replace 1,024 by 512 for the direct policy.

| Training set | Rows charged per training matrix | 1 stream | 10 | 100 | Limit |
|---|---:|---:|---:|---:|---:|
| Lengths 2–3 | 0 | 2,169.1 | 366.5 | 186.2 | 166.2 |
| Lengths 2–3 | 5 | 2,296.4 | 368.5 | 186.3 | 166.2 |
| Lengths 1–3 | 0 | 1,699.2 | 266.9 | 123.7 | 107.8 |
| Lengths 1–3 | 5 | 1,784.1 | 268.2 | 123.7 | 107.8 |

These crossings set $v=0$. Training FLOPs are always included. The [64 rows](../results/shared_prices.csv) also price checks at 100 FLOPs. The [pricing script](../experiments/price_shared.py) recovers integer totals from the frozen seed means and tests exact equality and both sides of each finite crossing. Reuse projects the measured means to fresh streams sharing the same rule. Only the trained weights persist. The projections compare specified policies with no cross-stream word cache.

**Why baseline choice matters.** Counting FLOPs alone, the continuous crossings against the cold random start are 4.57 and 4.29 streams. Against a zero predictor that still runs dense products they are 18.17 and 14.30. At complete streams the thresholds are 5 and 5, or 19 and 15. Both baselines do extra work compared with direct fallback.

### Length generalization without singleton labels

| Shared updates | First pass, aligned | First pass, shuffled | Mean adaptation steps, aligned | Mean steps, shuffled | Paired online FLOPs saved by alignment |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1.823% | 1.823% | 1,708.92 | 1,708.92 | 0 |
| 8 | 0.220% | 0.147% | 511.08 | 511.25 | 148 ± 532 |
| 32 | 3.556% | 0.049% | 499.17 | 511.75 | 11,199 ± 11,279 |
| 128 | 79.224% | 0.033% | 110.00 | 512.08 | 357,854 ± 39,796 |

Steps and FLOPs are per 512-word stream. The uncertainty is one standard error of the seed-level paired difference. Shuffling preserves the multiset of targets within each training length. At 128 updates, including singleton labels raises first-pass accuracy to 100% versus 0.138% under shuffling.

**A failed interpretation.** After eight updates the apparent exchange rate against a cold random start is 2.6245 online FLOPs saved per preparation FLOP. Shuffling yields 2.6241. A zero matrix also needs only one adaptation step per word because $XX^\top=I$ makes that update exactly one quarter of the target matrix. Much of the gain against random initialization is available without learning the rule.

**Counting.** A dot product of length $k$ costs $2k$ FLOPs. No multiplication is needed for the first letter. Each later letter costs 250 FLOPs for a forward product. A gradient update counts the forward products, residual, two reverse products per later letter, gradient accumulation and parameter update. An adapter step costs $4\cdot5^2\cdot8+5\cdot8+2\cdot5^2=890$ FLOPs. Comparisons, data generation and copies are excluded. The table reports support rows and verifier calls separately. The zero control in the CSV retains the dense forward path for a matched comparison.

[Code](../experiments/shared_words.py) · [All 18 rows](../results/shared_words.csv) · [Reproduction](../experiments/README.md#grammar-research-notes)

This is a synthetic transfer experiment. The query proof and its assumptions are independent of the optimizer. Neither supplies a scaling exponent for language models.
