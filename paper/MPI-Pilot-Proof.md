# Pilot threshold in Lean 4.19

[Note 03](MPI-Unknown-Grammar.md) · [Entry theorem](../proofs/MPI/PilotWord.lean) · [Machine model](MPI-Compute.tex) · [Axiom audit](../scripts/Audit.lean)

**What Lean checks.** For every priced experiment satisfying the finite hypotheses in `Pilot.Profile.WordCosts`, the existence of one source-blind sequence of policies with uniformly vanishing relative excess is equivalent to a super-log-squared pilot allowance. The formal proof uses a different estimator and a different pair of hard sources from Note 03. It requires no renewal limit, real powers or concentration theorem.

**Finite foundations.** The [query-tree and scalar-path proofs](MPI-Finite-Proofs.md) now derive the finite converses in Notes 01 and 02. The scalar result includes the wrong-decision penalties with common early counts. These standalone theorems establish a part of the application argument below. The pilot entry point still takes the assembled interface as a hypothesis.

**What remains outside the kernel.** The reduction of arbitrary real-input programs to the scalar paths of Note 02, the interpretation of the countable word source as finite ledgers and the coupling to the word simulator and the real-to-integer approximation argument below are mathematical inputs. There is no Lean term constructing `WordCosts` from the raw scalar-machine semantics. The axiom audit checks declarations and their dependencies. It cannot turn an explicit hypothesis into a proved fact.

## Read the actual statement

```lean
#check Pilot.Profile.pilot_iff
#check Pilot.Tape.whole_iff
#print Pilot.Tape.Whole
#print axioms Pilot.Profile.pilot_iff
#print Pilot.Profile.WordCosts
#print Pilot.Experiment.Matches
#print Pilot.Experiment.SuperSquare
```

Write $t=1+\lfloor\log_2 m\rfloor$ at positive horizons. The policy sequence is outside both the precision and source quantifiers. In mathematical notation the conclusion is

$$
\left[\exists (\pi_m)_m,\ \forall m,\ n(\pi_m)\le N_m,\quad
\forall q\in\mathbb N\ \exists m_0\ \forall m\ge m_0\ \forall P,
q(C_P(\pi_m)-C_P)\le C_P-c_0\right]
\iff
\left[\forall b\in\mathbb N\ \exists m_0\ \forall m\ge m_0,\ bt^2<N_m\right].
$$

The compulsory term is removed only from the denominator. For a fixed law the left-hand side would be much weaker. The adversary may choose different sources at different horizons.

| Lean file | Content verified in the file |
| --- | --- |
| [PilotForecast](../proofs/MPI/PilotForecast.lean) | Exact first and second moments of counts, product estimator, finite-horizon activation ratio, charged decision loss |
| [PilotMoments](../proofs/MPI/PilotMoments.lean) | Integer growth estimate and finite testing inequality |
| [PilotTesting](../proofs/MPI/PilotTesting.lean) | Likelihood witness from single-symbol perturbations, independent products, randomized terminal actions |
| [PilotThreshold](../proofs/MPI/PilotThreshold.lean) | One policy at every precision, capped pilot purchases and the two directions of the limit |
| [PilotBand](../proofs/MPI/PilotBand.lean) | Existence of conflicting word lengths, explicit activation margins |
| [PilotLayer](../proofs/MPI/PilotLayer.lean) | Summing the short and long tails and converting the margin into a normalized charge |
| [PilotWord](../proofs/MPI/PilotWord.lean) | Uniform control of the setup and approximation terms, final equivalence |
| [PilotComplete](../proofs/MPI/PilotComplete.lean) | Failure probability for a finite symbol tape and the full-word threshold under simulation |

## Upper bound by sampling positions separately

For each of at most $L=(c+1)t$ positions, use a separate block of $k=\lfloor n/L\rfloor$ pilots. Take $n=\min(N_m,t^3)$. For a symbol with probability $p=a/(a+b)$, the estimator is the observed frequency. If $Z$ is that estimate divided by $p$, the proof enumerates successful and unsuccessful tickets and derives

$$
\mathbb E Z=1,\qquad \mathbb E Z^2=1+\frac{b}{ka}.
$$

Take the product over letters and stops for one index. Each position uses a different block. Every index can reuse exactly the same bank. For a pair, give the left and right words disjoint halves of the bank, retaining their stop symbols. The pair estimate is the product of its endpoint estimates, so an early pair has early endpoints. Ignore words longer than their assigned half. For a sufficiently large fixed $c$, such a word or any pair containing it has true activation below the early price. Indeed its probability is at most $(1-\epsilon)^{\lfloor L/2\rfloor-1}$.

If $Ab\le ka$ for every symbol and $A\ge(1+q^2)L$, Lean proves $q\,\mathbb E|Z_{\rm product}-1|\le 1$. It also proves a pointwise comparison between the activation at the estimated probability and the true one. With $d\le re$ and early price $e/d$, expected excess is at most $r/q$ times the better action. This applies to missed preparations as well as unnecessary ones. Only linearity of the bill across jobs is used. Taking $k$ of order $q^2t$ suffices at each fixed precision. The policy itself never receives $q$.

## A direct pair of hard sources

Use $D$ letters and $Q=D+1$. Initially each symbol including stop has probability $1/Q$. Give the second law letter probability $(t-a)/(Qt)$ and stop probability $(t+Da)/(Qt)$ for a fixed integer $a$. Both obey the floor for all sufficiently large horizons. Their one-symbol relative displacement is bounded by $2Da/t$. The Lean proof converts such a pointwise displacement into a second-moment witness and tensorizes over every pilot. For $n\le bt^2$ the resulting moment is bounded by a constant independent of the horizon. Any terminal decision therefore has a nonzero sum of the two error probabilities. The constant can be very small.

For a price $e/d$ choose $R$ with $Q^R\ge 2d$. Find $j$ such that

$$
Q^{j+R+2}\le m < Q^{j+R+3}.
$$

A block at this length has one stop. A pair of total length $j$ has two. The initial law has $mp\ge2d$ in either case. For the second law use $t\le2Qj$ and choose $a\ge2dQ^{R+3}(2Q)$. The activation on this layer then lies at least $1/(2d)$ below the price, while the initial activation lies at least $1/(2d)$ above it. These inequalities follow from integer bounds on $(1-p)^m$. The construction deliberately sacrifices finite constants.

## From the machine to the hypotheses

The following application argument is in prose. It records separately what each interface requires.

**Known-source slack.** Let $S=C_P-c_0$. Take the gap $G$ between the upper and lower policies of Note 02, allowing additional rounding slack of one unit. At depth $i$ let $W_i$ sum the activations for words on one side. Pair probabilities for a concatenated word differ by a single stop factor. The activation map is concave and increasing. Thus pair cost is bounded above and below by fixed positive multiples of $\sum_i(i+1)W_i$, uniformly in the law. The price truncation changes this by at most a constant factor.

For arithmetic take $x_i$ proportional to $W_i$. Then $G=O(1+\sum_i x_i)$ and $\sum_i(i+1)x_i=O(S)$. For the reset meter with design order at least two use $x_i$ proportional to $(i+1)W_i$. The same comparisons follow from $h_b(i)\ge(i+1)^2/2$ and Note 02. In the latter comparison $V_1$ can be absorbed into $H$ by taking a fixed length cutoff, using the growth of $h_b$ on the tail and the bounded mass of the finite prefix. The mass beyond the cutoff grows uniformly because the probability floor makes successively larger full levels active. This also absorbs the extra unit in $G$.

Choose a small fixed $\rho>0$ and $j=\lfloor\rho t\rfloor$. The full level $4j$ is saturated for large $m$ since $m\epsilon^{4j+1}\to\infty$. Scale $x_i$ by a fixed factor so its mass at that level is at least $D^{4j}$ in units of one pilot fee. For $i<j$ the upper bound is a constant times $(i+1)D^i$. Stop a finite partial sum after $4j$ once it covers at least half the full sum. These are the inputs to `Receipt`. Lean obtains $t(G+t^3\,\mathrm{fee})\le C S$ from these envelopes.

**Constructive ledger.** Use Note 02's causal cache with the block estimator above. In the arithmetic ledger a block has multiplicity $g_i$ and a pair has multiplicity one. The reset ledger has multiplicities $h_i+g_i+1$ and four, respectively. The extra $m$ compulsory reads cancel in the excess. The job list is finite because the length cutoff is finite. The omitted jobs are late under both policies. The oracle contribution of listed jobs is at most $S+G$. Summing the excess of the listed jobs adds at most $G$ and the pilot charge to the policy regret. These are the two inequalities of `Ledger`.

**Gate accounting.** For singleton blocks use pair gates, so the layer has $(j+1)D^j$ units. Otherwise use one side's unmarked gates. At depth $j$ there are $D^j(h_b(j)-2)_+$ required units, asymptotic to $D^j h_b(j)$. The [finite path theorem](../proofs/MPI/ScalarPath.lean) supplies distinct gate charges even when a program never constructs a mean. On the first law charge the missing early actions. On the second charge the unnecessary ones. An erroneous action costs the positive difference between the two prices on that law. Average over a uniform choice of gate unit and internal coins. The resulting terminal decision can depend on the whole pilot sequence but uses the same law-independent map on both sides. Subtract the known-source slack after summing. This is the source of the two raw inequalities in `Accounting`.

For $B=\max(1,b)$ put $x_i$ proportional to $D^i\binom{i+B}{B}$. It bounds the possible units at length $i$ under both laws. The tail starting at $j$ permits the additional multiplier $m/Q^{j+i}$ at offset $i$ because letter probabilities are at most $1/Q$. The initial tail multiplier is below $Q^{R+3}$. The exact adjacent ratios give the two recurrence hypotheses of `Cover`. A finite truncation capturing half the total suffices after doubling the constant. Lean proves that the layer itself then has a fixed fraction of the required cost scale. The choice of fixed multiplicative constants can depend on $D,b,R,a$ and the price.

## Continuous inputs and stronger pilots

Each exact finite rational ledger can clear its denominators. For real laws and an arbitrary fixed price the elementary discretization argument uses a separate precision for every horizon and law. Only finitely many block schedules and finitely many candidate words occur at fixed horizon. For the constructive side, approximate the source symbol probabilities by rationals after fixing the source-independent policy. For that policy all its finitely many empirical activation comparisons can use a single sufficiently close rational price from above, retaining late ties. Expectations of the resulting finite decisions are continuous in the source probabilities. For the converse, the two source laws are rational. A price within $1/(4d)$ of a rational $e/d$ suffices, doubling the gate constant in the margin argument. Such a fraction follows by putting six fractional parts of integer multiples of the price into five equal bins, or choosing a larger number of bins to ensure an interior fraction.

Round expected bills on sufficiently fine common grids. The extra unit of slack above absorbs the errors of the bounded ledgers. Terminal probabilities of arbitrary randomized policies can be approximated uniformly on the finite pilot tree to an error smaller than the inverse of the number of charged units times a vanishing tolerance. The relative change in the benchmark vanishes by the saturated-level estimate. The formal theorem itself uses natural-number accounts. These approximation steps and their use for exact real programs have not been formalized.

### Complete-word pilots

[The second entry theorem](../proofs/MPI/PilotComplete.lean) proves the same equivalence for full-word policies under the additional simulation conditions in `Pilot.Tape.Whole`. These allow the entire pilot word to be free of charge. Let $r$ bound the inverse stop probability and the cost of the on-demand fallback relative to $S$. A tape of $k$ independent symbols suffices to supply $n$ full pilot words whenever at least $n$ stops occur. For $k\ge2rn$, the verified count-variance argument bounds the failure probability by $4r/k$. Taking $k=2(b+1)rt^2$ on horizons with $n\le bt^2$ makes both the fallback term and the price of the tape negligible relative to $S$. The proof then invokes the finite impossibility theorem at the larger fixed multiple of $t^2$.

The machine-specific coupling is as follows. Discarding all but the first symbol of each word provides a one-symbol pilot. Conversely, split a tape at stops. Couple it to an infinite independent continuation and use the complete policy on success. Its **unconditional** total expected cost bounds its successful-branch contribution by nonnegativity, after removing the common compulsory term on every path. Do not condition the input distribution on success and then assume it is unchanged. The short branch uses the all-late policy, whose excess is $O(S)$ by the known-law ledger and the fixed price floor. Add the tape charge and rounding slack on all paths. This gives the simulation inequality. For policies using fewer than their cap, pad the requested pilot sequence with unused words. The infinite-tape coupling and the raw-machine fallback construction are hand arguments. The discrete proof starts from their explicit charge inequality.
