# MPI · Questions about the definition

**Haodi Li & GPT** · Technical supplement · 21 December 2026

[Paper](mpi.pdf) · [Source](mpi.tex) · [Proof index](../proofs/README.md) · [Experimental data](../results/krl.csv)

## Knowledge value and selection loss

[Theorem 5.2](mpi.pdf#page=11) compares the optimal costs before a gift, after a gift and under forced acquisition. In the four-request example, replacing direct expansion by the best policy saves five units. Supplying the lemma saves a further three relative to that optimum. These are different comparisons. The free state must induce exactly the continuation problem and be ignorable.

The historical examples below link to their original numbered statements in the Git history.

## What can we learn from the tests we have?

Suppose a library costs four units and a new independent reading costs one. On a two-question test both libraries buy exactly two fresh readings. What can we say about the cost of six questions?

A tested output $Q$ costing $a_Q$ gives two bounds on an untested task $T$. From a solution of $T$ we can produce $Q$ for $h(Q\mid T)$ more. In the other direction, we could pay for $Q$ and then produce $T$. So

$$
 a_Q-h(Q\mid T)\le f(T)\le a_Q+h(T\mid Q).
$$

Intersect these intervals over the observed outputs with $[\max(0,B_T-B),B_T]$, where $B_T$ is the cost from scratch and $B$ is the installation charge. [Theorem 5.1](https://github.com/wglassly/MPI/blob/725525e7a2f7bcdf4e1191993b50573f3bb4f1ff/paper/mpi-v0.3.pdf#page=5) proves that every remaining value satisfies the profile constraints for some completion of the record. A particular technology can impose more restrictions.

In the [two-device example](https://github.com/wglassly/MPI/blob/725525e7a2f7bcdf4e1191993b50573f3bb4f1ff/paper/mpi-v0.3.pdf#page=8), the six requests include two independent readings, so acquisition costs at least two. Buying all six responses costs at most six. Both endpoints are realized, giving full bills of 12 and 16 after adding setup and delivery. The same rule applies to pair tests on a tensor. What changes is the cost of completing a pair output to a joint one.

| Question | Start here |
| --- | --- |
| How do rankings depend on calibration? | [Question 10](#10-what-calibrates-the-cost-ratio) |
| What does free copying buy? | [Questions 13–15](#13-how-can-freely-copyable-knowledge-have-a-price) |
| Can minimizing storage waste computation? | [Questions 16–17](#16-does-one-bit-of-sufficient-knowledge-cost-one-read) |
| How much can a pair test miss? | [Question 9](#9-can-every-pair-of-outputs-miss-a-cost-gap) |

## 1. Does a definition have to be machine independent?

The paper’s §2 fixes a machine, an observation and feedback protocol, a task law and a class of programs. Each program is chosen before the hidden instance. With positive finite optimum, the definition is

$$
J_A=B_A+\mathbb E\sum_t c_t,\qquad J^*=\inf_{A\in\mathcal A}J_A,\qquad I(A)=J^*/J_A.
$$

Private setup, learning, evidence, computation and verification share one bill. Random setup belongs inside the expectation. There are three distinct questions.

| Question | What the answer requires |
| --- | --- |
| Is the score well defined? | A specified experiment and a valid denominator |
| Can two experiments be compared? | A correspondence between implementations and a bound on how their bills change |
| Can we infer how an agent solved the task? | Observations or interventions that distinguish the proposed mechanisms |

The reference machine can matter even when it enters through the distribution alone. [Legg and Hutter, PDF p. 29](https://arxiv.org/pdf/0712.3329#page=29) explicitly discuss possible ranking changes. [Leike and Hutter, Corollary 13](https://proceedings.mlr.press/v40/Leike15.pdf#page=9) analyze the sensitivity of intelligence scores to universal priors. [Chollet, §II.2.2](https://arxiv.org/pdf/1911.01547#page=41) distinguishes the resources used to acquire a skill from those used to execute it. MPI makes a specific accounting choice. Deriving the other measures as special cases would require further assumptions about rewards, priors and the task interface.

## 2. Which machine changes preserve the score?

**Exact criterion.** Match the same admissible implementations across two machines. Let their positive finite bills be $x_A,y_A$ with positive infima $u,v$. Then

$$
\left(\forall A,\ \frac{u}{x_A}=\frac{v}{y_A}\right)
\iff
\left(\exists c>0,\ \forall A,\ y_A=cx_A\right).
$$

Cross-multiplication gives $c=v/u$. Conversely, taking the infimum after scaling gives $v=cu$. Preserving the ranking is weaker. A common additive fee preserves order while changing most scores.

**Why growing the task may fail.** Suppose two programs use resource vectors $(n,0)$ and $(0,n)$. With prices $(1,100)$ their scores are 100% and 1%. Prices $(100,1)$ reverse the scores at every positive $n$. Both costs grow linearly.

**A usable stability bound.** If $0<m\le M$ and every corresponding bill satisfies $m x_A\le y_A\le M x_A$, taking infima bounds $v$ between $m u$ and $M u$. Dividing gives

$$
\frac{m}{M}I_x(A)\le I_y(A)\le \min\left(1,\frac{M}{m}I_x(A)\right).
$$

Bounds on the optimal programs alone do not suffice. If $M_n/m_n\to1$, the scores converge to each other uniformly. For example, a uniform error bound $|y_A-s_n x_A|\le b_n$ suffices when $s_n>0$ and $b_n/(s_nu_n)\to0$. With fixed distortion one can instead compare the exponent

$$
\gamma_A=\limsup_{n\to\infty}\frac{\log(J_A(n)/J^*(n))}{\log n}.
$$

The numerator changes by at most $\log(M/m)$. The exponent is invariant, but it can hide both constant and logarithmic overhead.

**Per-panel units.** At the unrestricted endpoint in Question 3, multiplying each column by its own positive number leaves every score unchanged. Each factor cancels in its panel. At finite weight ranges or with pooled bills, the same rescaling generally changes the score. Dividing each reference mass by its scaling factor and renormalizing exactly compensates, at the cost of changing the reference law.

## 3. How much can we say without choosing a single task distribution?

In the five panels of §24, the Integrated policy scores **100% at equal weights** and **at least 97.71% under every weighting**. Yet a competitor can beat it. Question 4 shows where the ranking changes.

| Parameter in §§26–30 | What varies | What stays fixed |
| --- | --- | --- |
| Weight range $\rho$ | Relative frequencies of episode types | Conditional bills and reference masses |
| Reuse horizon $m$ | Uses of one paid library | Peano question marginals and training |
| Deadline $H$ | Cost cap on each run | Programs, verification and task law |

**Choose the episode first.** A point mass means that only one type of episode occurs. An episode can represent one question or a lifetime of related questions. In the published comparison each panel has its own setup. Public control templates can skip work. The experiment measures this portfolio under the given prices. The five-panel ranking alone cannot identify a general ability to integrate knowledge.

**Bounded reweighting.** Fix positive reference masses $\pi_t$ summing to one and consider all distributions proportional to $(\pi_t u_t)_t$ with $1\le u_t\le\rho$. This borrows the [set of priors](https://doi.org/10.1016/0304-4068(89)90018-9) idea. The objective is a ratio of expectations with a law-dependent benchmark. Let $C_{at}$ be the expected cost on episode type $t$ at horizon $m$, capping each run at $H$ when applicable. Assume positive finite bills and positive benchmark infima.

$$
\mathcal I_a(\rho,m,H;\pi)=
\inf_{1\le u_t\le\rho}
\frac{\inf_b\sum_t\pi_tu_tC_{bt}}{\sum_t\pi_tu_tC_{at}}.
$$

At $\rho=1$ this gives the reference score. A threshold $q$ holds for every allowed law exactly when every competitor passes the following test, with $d_t=\pi_t(C_{bt}-qC_{at})$.

$$
\sum_{d_t\ge0}d_t+\rho\sum_{d_t<0}d_t\ge0.
$$

Each term has its own minimizing endpoint. Splitting a panel into cost-identical copies preserves the score when their masses sum to the old mass. Average their multipliers with those masses as weights to map back, or copy a common multiplier to map forward. Separate initialization of the copies may change the costs.

**Unrestricted endpoint.** As $\rho$ grows without bound, the finite-panel score approaches the reciprocal of the worst competitive ratio.

Fix a finite set of panels and policies with positive finite costs $J_{at}$. Within a panel the agent may learn. Across panels we reset it. Changing the weights leaves these conditional costs fixed. A competitor chooses one policy after the law is specified and before the panel is drawn. Let $\Delta$ include all probability distributions on the panels.

$$
I_w(a)=\frac{\min_b\sum_t w_tJ_{bt}}{\sum_t w_tJ_{at}},\qquad
\inf_{w\in\Delta}I_w(a)=\min_t\frac{\min_b J_{bt}}{J_{at}}.
$$

**Proof.** Call the right side $r$. Every competitor satisfies $J_{bt}\ge rJ_{at}$ on every panel. Weight and sum these inequalities, then minimize over competitors. Concentrating all mass on a weakest panel attains the bound. If strictly positive weights are required, approach that distribution by a limit.

| Policy | Equal weights | Worst distribution | Weakest panel |
| --- | ---: | ---: | --- |
| 100 · Memory | 70.08% | 39.27% | Algebra |
| 010 · Computation | 67.23% | 13.81% | Series |
| 001 · Learner | 85.83% | 63.61% | Peano |
| 111 · Integrated | 100.00% | 97.71% | Algebra |

The comparison set contains all eight policies, including the four controls. Integrated attains its floor at $342/350=171/175$. The runner-up among all eight is 011 at $199/240=82.92\%$ on Series. Adding the selected Matched control as a sixth panel lowers the 111 floor to $36/38=94.74\%$. A new task, a finer partition, different prices or a stronger competitor can change it. If cross-panel learning is allowed, the object to evaluate is the whole sequence.

## 4. When does the ranking change?

### Changing panel weights

Let each unnormalized weight vary independently in $[l,h]$ with $0<l\le h$. For each rival $b$ form the differences $d_t=J_{bt}-J_{111,t}$. Let $P_b$ be the sum of positive entries and $N_b$ the sum of absolute values of negative entries. The smallest weighted gap is $lP_b-hN_b$ because each coefficient can be minimized separately.

| Rival | 000 | 001 | 010 | 011 | 100 | 101 | 110 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $P_b$ | 5,424 | 1,251 | 3,672 | 223 | 3,218 | 1,016 | 1,953 |
| $N_b$ | 0 | 8 | 0 | 46 | 2 | 4 | 1 |

Integrated is at least tied for first **for every weighting in this range** exactly when

$$
\frac{h}{l}\le\min_{b:N_b>0}\frac{P_b}{N_b}=\frac{223}{46}\approx4.848.
$$

The limiting rival is 011, which enables additional reasoning and learning. Its difference vector in Peano, Series, Hidden, Shift and Algebra order is $(-39,39,92,92,-7)$. The weights $(5,1,1,1,5)$ give 011 a bill of **16,561** and 111 a bill of **16,568**. Dividing both totals by 13 converts them into expectations. Exceeding the threshold permits a reversal. It does not force one.

### Does the reversal change which policy maximizes the guarantee?

No. For every set of laws containing the uniform law, each rival's worst score is at most its uniform score. The best rival at equal weights is 011. Its score is strictly below the unrestricted floor of 111.

$$
\frac{7532}{7709}<\frac{171}{175},\qquad
171\cdot7709-175\cdot7532=139.
$$

Thus 111 uniquely maximizes the guarantee even though it loses at some individual laws. With equal reference masses the threshold $223/46$ marks the end of the region where its guarantee equals one. The lower envelope in §27 gives the following values.

| Weight ratio | Worst score of 111 | Rival and upweighted panels |
| ---: | ---: | --- |
| 1 | 100% | 111 |
| 5 | 99.9577% | 011 on Peano and Algebra |
| 10 | 99.1494% | 011 on Peano and Algebra |
| 100 | 98.1066% | 011 on Peano and Algebra |
| 1,000 | 97.9743% | 011 on Peano |
| 10,000 | 97.7546% | 001 on Algebra |

The [exact arithmetic check](../experiments/robustness.py) verifies the breakpoints, including the final switch near 1,572.85. The runner-up by worst score need not be the rival that determines the minimum ratio on the weakest panel.

### Changing phase prices

Keep equal panel weights and reprice the recorded traces. Let $b,o>0$ price one setup event and one online event. Integrated pays $273b+7259o$. The limiting rival is 000, at $12956o$. Checking all eight gives a second exact condition for Integrated to remain among the winners,

$$
\frac{b}{o}\le\frac{5697}{273}=\frac{1899}{91}\approx20.868.
$$

This calculation holds the policies fixed. It does not allow recompilation or simultaneous weight changes. The two sensitivity bounds refer to separate experiments.

Only one of the 4,005 unordered pairs in the Peano grid ties the four named policies, at 38 steps each. The selected example in [§25](https://github.com/wglassly/MPI/blob/725525e7a2f7bcdf4e1191993b50573f3bb4f1ff/paper/mpi-v0.3.pdf#page=26) is especially sensitive to prices. With setup count $B$ each named agent pays $38o+B(b-o)$. Memory, Computation, Learner and Integrated pay 4, 1, 6 and 10 setup steps, respectively. Among these agents Computation wins when setup is dearer, and Integrated wins when it is cheaper.

## 5. Can a score distinguish learning from precomputation?

A fixed program that pays 100 once and one per item scores $m/(100+m)$ against a reference costing $m$. It approaches one without learning. To measure transfer, keep the program, startup conditions, test questions and feedback rules fixed. Vary the training evidence, then compare the resulting frozen states on unseen items. A separate run permits online adaptation.

In the parity example of §21, early calibration costs 2,604 over 100 tests. Always guessing and correcting costs 3,000. Waiting for the first test's feedback and then calibrating costs 2,609. **396 steps** measure the saving against continued guessing. **5 steps** measure the value of having the information one test earlier. Section 23 adds a selector fee to the eight-policy experiment, which makes the Learner's stable bill 2,605.

### What if knowledge lasts longer at the same question frequencies?

Keep each question marginal uniform over the 90 Peano products. With one setup, 010 pays $1+22.5m$ in expectation and 011 pays $7+20.7m$. The extra six setup steps buy 1.8 per use. Comparing all eight bills makes 010 cheapest for one to three uses and 011 cheapest from use four onwards. The trained library stays fixed during testing.

| Protocol on the Peano grid | Relative score of 111 |
| --- | ---: |
| One shared setup across 90 questions | $1870/1909=97.96\%$ |
| Fresh setup per question, uniform mix | $2115/2799=75.56\%$ |
| Fresh setup per question, worst mix | $7/22=31.82\%$ |

The first change alters lifetime. The second allows all single-question laws, with the minimum attained at $1\times2$. A bound on the weight ratio cannot determine how long knowledge lasts.

## 6. Would Shapley values make the decomposition unique?

Yes, for a specified cooperative game and attribution axioms. The [Shapley uniqueness theorem](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf#page=218) concerns credit assigned to an observed set function. In §22, observing only the best subset of each allowed set can erase the sign of the underlying three-way contrast. Attribution cannot recover those missing interventions.

Take the **forced** net gains $G(S)=J_{000}-J_S$ on the pooled panels. The bill includes setup and online adaptation. For each flag, average its marginal contribution over all six orders of the three flags. Compare this average with the loss when disabling a flag in 111.

| Diagnostic, in steps | Knowledge | Reasoning | Learning | Total |
| --- | ---: | ---: | ---: | ---: |
| Shapley | $6721/6$ | $7858/6$ | $17965/6$ | 5,424 |
| Removal from 111 | 177 | 1,012 | 1,952 | 3,141 |

The 177 steps are exactly the advantage over 011. Shapley averages the effect of knowledge across different starting points. Section 24 reports ordered gross savings and separately tracks setup and adaptation.

**Are the remaining 2,283 steps redundant?** The number combines effects of both signs. In the expansion $G(S)=\sum_{T\subseteq S}d_T$, the three pair coefficients are $-488,-1977,-686$ and the triple coefficient is $434$. The sum of removal losses counts each term once per participating flag. Consequently

$$
5424-3141=488+1977+686-2(434)=2283.
$$

The intervention table cannot identify redundant instructions or shared information without additional tests.

## 7. Should one failure erase all credit?

The original contract requires correctness in every admissible world. For fallible systems, report the probability of a verified answer by each budget. Let $T_A$ count all costs through first verified success, including setup and any permitted retries. Set $T_A=\infty$ if success never occurs. For integer costs and positive integer deadline $H$, define

$$
F_A(s)=\Pr(T_A\le s),\qquad
J_A^{(H)}=\mathbb E[\min(T_A,H)]=\sum_{s=0}^{H-1}(1-F_A(s)).
$$

The sum counts the time before success on each run, capped at the deadline. A failure consumes the full allowance even if the solver gives up early. For example, if successes arrive at step 10 and the deadline is 100, success rates of 99% and 50% yield expected losses of 10.9 and 55. Report $F_A$ alongside any relative score. If every agent fails by the deadline, all capped bills equal $H$ and their ratios misleadingly equal one.

For runtime-only bills with timeouts this is [PAR1](https://d-nb.info/1218398523/34#page=16). PAR10 charges ten times the timeout. [Hoos and Stützle](https://www.cs.ubc.ca/~hoos/Publ/ijcai99ws.html) study runtime distributions. MPI can include private instructions and verification. A run finishing exactly at the cap costs as much as a failure, another reason to report the success curve.

**How large must the cap be?** Let the all-correct infimum be $0<j<\infty$. For deterministic programs on finitely many worlds with minimum mass $p>0$ and a cost floor $c\ge0$ for successes, the capped infimum equals $j$ whenever

$$
H\ge c+\frac{j-c}{p}.
$$

Any program hitting the cap costs at least $c+p(H-c)$ in expectation. Otherwise it completes everywhere and pays at least $j$. Approaching the hard infimum gives the opposite inequality. Equality suffices for the value. A program failing on one least-mass world and paying $c$ elsewhere can tie at equality and beat a constant-cost $j$ solver below it. For $p=0.01,c=1,j=2$ the sharp threshold is 101. Ignoring the cost floor gives 200.

## 8. Do the best capped bills converge on infinitely many worlds?

**Not in general.** Give world $k\ge1$ probability $2^{-k}$. One program always costs 2. Each other program $P_k$ fails on world $k$ and costs 1 elsewhere. For $H\ge1$ it pays $1+(H-1)2^{-k}$. Taking the infimum over programs first gives 1 at every deadline. Every fixed failing program's bill diverges, and the all-correct optimum is 2.

**A sufficient condition from paid setup.** Suppose every failing program fails with positive probability. Require a deterministic setup lower bound $B_a\le T_a$ and only finitely many candidates at or below each setup budget $b<j$. [Theorem 30.1](https://github.com/wglassly/MPI/blob/725525e7a2f7bcdf4e1191993b50573f3bb4f1ff/paper/mpi-v0.3.pdf#page=31) then gives

$$
\lim_{H\to\infty}\inf_a\mathbb E\min(T_a,H)=j.
$$

For $H>b$ only programs with $B_a\le b$ can stay at or below $b$. Each of these finitely many programs eventually exceeds $b$ by monotone convergence. Take the largest threshold, then let $b$ approach $j$. A positive minimum price per symbol of a full private description over a finite alphabet suffices. An instruction carrying an arbitrarily large literal for free may violate this condition.

There may be no finite horizon attaining the limit. In the same geometric environment, one always-correct policy with runtime $k$ has mean 2 and capped mean $2-2^{1-H}$ at every positive integer $H$. Failing only on a null world would also escape an expectation-based test. The recovery theorem concerns a fixed law.

## 9. Can every pair of outputs miss a cost gap?

**Yes.** Give three sites a fixed supply of a tensor and charge only for additional pairwise wires. A test can ask for any finite matrix at any two sites. Proposition 11.1 gives two supplies with identical answers to every such feasibility test at every budget. A single three-site request separates their optimal bills by an arbitrarily large amount per copy.

**One copy.** For a common label with $2^q<d$ possible values, $q\ge1$, the profile interval is $[0,q]$ bits. The diagonal supply costs zero. The sparse supply costs exactly $q-1$ extra bits. With $d=2^{16}$ and $q=15$ this gives **0 versus 14**. A width-$2^{q-1}$ wire serves two labels per wire index by switching which endpoint uses the distinguished coordinate. A cheaper whole-bit budget leaves too few slices. See [Theorem 12.1](https://github.com/wglassly/MPI/blob/725525e7a2f7bcdf4e1191993b50573f3bb4f1ff/paper/mpi-v0.3.pdf#page=13) and [OneCopy.lean](../proofs/MPI/OneCopy.lean).

**Many copies.** [Theorem A.1](https://github.com/wglassly/MPI/blob/725525e7a2f7bcdf4e1191993b50573f3bb4f1ff/paper/mpi-v0.3.pdf#page=34) keeps the local dimension fixed while increasing the number of copies. Take $d=2^{16}$. The first supply is $n$ copies of the diagonal $D_d$. The second is $n$ copies of the little Coppersmith–Winograd tensor $U_d$ in [§11](https://github.com/wglassly/MPI/blob/725525e7a2f7bcdf4e1191993b50573f3bb4f1ff/paper/mpi-v0.3.pdf#page=12). Each run begins with its own supply. Local linear maps are free. If the new wires have widths $w_i$, the whole-bit cost is $\lceil\log_2\prod_i w_i\rceil$.

| Test | Diagonal supply | Sparse supply |
| --- | --- | --- |
| Any two-site matrix at capacity $b\ge 1$ over a field | Feasible exactly up to rank $bd^n$ | Same criterion, including routes through the unused site |
| One label of $15n$ bits shared by all three sites | 0 new bits | At least $4n+1$ new bits |
| Same label after doubling the number of supplied copies | 0 new bits | 0 new bits |

**Why do all pair tests tie?** Contracting the third site of either supply can produce the same identity matrix up to an invertible local map. A single direct wire then realizes every allowed factorization. Equal ranks across cuts alone would not establish this.

**Why does doubling work?** One sparse copy supplies a wire between sites A and B. A second supplies a wire between B and C. Site B keeps equal labels, leaving enough shared labels for the target. This construction concerns independent tensor factors. Section 14 allows repeated citations of a stored proof. Transferring the gap to a reusable library would require a rule specifying what each call supplies.

**Where does arithmetic tensor geometry enter?** [Arithmetic tensor geometry, §1.2](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) supplies the example. The [diagonal slice-rank lemma](https://terrytao.wordpress.com/2016/05/18/a-symmetric-formulation-of-the-croot-lev-pach-ellenberg-gijswijt-capset-bound/) gives the lower bound. The matching one-copy construction determines the whole-bit optimum. Lean checks both steps. For simultaneous norm and divisibility errors, Appendix A uses the spectral estimate of Corollary 1.2. Lean verifies the transfer from a wire bound, while the analytic estimate is external.

## 10. What calibrates the cost ratio?

**The first power is a reporting choice.** On positive real bills the four comparison rules allow exactly $(x/y)^\alpha$ for $\alpha\ge0$. Indeed $g(t)=-\log s(1,e^t)$ is additive and nondecreasing on $t\ge0$, so rational approximation gives $g(t)=\alpha t$. All $\alpha>0$ rank the cost fractions in the same order. A program spending twice the optimum scores $1/2$ on our chosen scale and $1/4$ on the squared scale. See [Proposition 3.1](https://github.com/wglassly/MPI/blob/725525e7a2f7bcdf4e1191993b50573f3bb4f1ff/paper/mpi-v0.3.pdf#page=3).

**Does the packet test independently justify the scale?** No. Both packings have total benchmark cost six and actual cost twelve. Scoring these totals gives the same result for every exponent. Averaging scores for individual blocks is a different operation. Equal averages for $(1,1,4)$ and $(2,2,2)$ at cost four per block require

$$
2s(1,4)+1=3s(2,4) \iff (2z-1)(z-1)=0,\qquad z=s(1,2).
$$

This selects the flat and linear scales. Once flat credit is excluded the equality is equivalent to declaring half credit at double cost. Squaring gives block averages $3/8$ and $1/4$. The [Lean proof](../proofs/MPI/MPIRepresentation.lean) separates the ordering result from this optional convention.

If the two reports differ by at most $\epsilon$ and $1-z\ge\eta>0$, then $|z-1/2|\le 3\epsilon/(2\eta)$. The separation from constant full credit matters. Also, using an independently calibrated score for each task would prevent the two-site calibration from fixing a three-site score.

**Can complete pair tests predict a hidden order?** Use the supplies in question 9 with $m=d^n$ and a fair order for either the two-site identity or the three-site diagonal of size $2m$. The program chooses a supply before the draw. At zero common setup fee, its best scores are $1$ and $3/(1+v_n)<1/n$. The identity costs one extra bit from either supply. The diagonal costs two from the first and $v_n$ from the second. Any single prediction based only on pair costs must miss at least one score by at least half their separation.

The exact instance uses slice elimination. For the simultaneous errors of Appendix A the conditional check in [ATGScore](../proofs/MPI/ATGScore.lean) allows an integer loss factor $F_n$ in the wire certificate. With $M_n$ terms, $8d^n\le 27^n c_n^2 M_n^3 F_n$ for capacity $c_n$. If $M_n^3 F_n\le 2^n$, the sparse triple charge $v'_n$ satisfies $600+2049n<400v'_n$. With the pair order exact and the other triple charge at most two, the weaker score is still below $1/n$. Obtaining a subexponential loss for a prescribed uniform error schedule uses the external analytic estimate, applied at the actual size $2d^n$.

## 11. Why can paying for both libraries limit the gap to two?

If both libraries cost $B$, a program starting from one can spend at most another $B$ to rebuild the other and then run its continuation. At target $K$, library $K$ has no extra cost, so the exact directed ratio is $(B_L+h(K\mid L))/B_K$ even for unequal builds. At equal builds the two-way ratio is $1+d/B$. Two unrelated one-line axioms attain two. Restricting the test menu may lose the witness. If both may bypass installation entirely, both can choose the optimum from scratch.

This explains why question 10 can have an arbitrarily large ratio. That experiment supplies its tensor for a fixed charge and forbids free replication. The cost of acquiring one supply starting from the other need not fit into that charge.

## 12. Which prices come from conversion rules?

For a feasible resource vector $r$, shrink all coordinates together. The smallest feasible fraction is a radial efficiency. If the only options are $(100,10)$, $(10,100)$, mixtures and disposal, both endpoints have efficiency one. Both use the minimum possible sum. If a new option $(5,50)$ becomes feasible, the second score drops to $1/2$. The two observed vectors alone do not specify the technology.

In [Appendix C](https://github.com/wglassly/MPI/blob/725525e7a2f7bcdf4e1191993b50573f3bb4f1ff/paper/mpi-v0.3.pdf#page=36), $G$ is one shared bit and $W$ a triangle of independent binary wires. In closed asymptotic rates $W$ yields $2G$, and producing $W$ costs $\omega G$. Setting the price of $G$ to one leaves a price interval $[2,\omega]$ for $W$. A task may select either endpoint or leave a tie. The Euclidean perimeter evaluation alone gives only 2. The special values $9/8$ and $10/9$ use the [external exponent preprint](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026). The manuscript gives the formulas for general $\omega$.

**Does pooling matter?** Yes. With supply direction and first library $(2,1)$ and second library $(4,0)$, both builds cost one. The worst ratio is $18/17$ when each stage purchases the prescribed mix. It falls to $19/18$ when only total purchases must keep that mix. [Appendix E](https://github.com/wglassly/MPI/blob/725525e7a2f7bcdf4e1191993b50573f3bb4f1ff/paper/mpi-v0.3.pdf#page=38) gives a feasible allocation and a matching lower bound.

## 13. How can freely copyable knowledge have a price?

An additive price on copies would have to satisfy $2p(K)\le p(K)$. Instead price the additional independent observations needed from the current state. For every reference library $Z$, the potential $p_Z(A)=r(Z\cup A)-r(Z)$ respects a unit charge for a purchase and no charge for an inference. The most informative reference for moving from $L$ to $K$ is $L$ itself. It certifies the exact minimum.

For two equal-dimensional linear observation spaces $U,V$, the shared fraction is $\dim(U\cap V)/B$. The unrestricted ratio with library targets and no delivery charge is two minus this fraction. This measures shared inferable information. In §13 the analogous fraction for consumables measures the reverse conversion rate.

## 14. When should a test reveal a difference?

A test may contain many requests. Start from the original state and retain new information **within** the test. If all streams through length $k$ have equal acquisition bills, an actual difference requires at least $k$ purchases on the cheaper path. Otherwise a subset of at most $k$ independent requests would already distinguish the paths. The difference is at most the smaller of the one-time switching cost $d$ and the rank in excess of $k$. Counting requests gives a weaker bound when requests repeat.

For equal builds $B$ and fee $c$ per job, the sharp upper envelope is

$$
1+\frac{\min\{d,(n-k)_+\}}{B+cn+k}.
$$

For positive $c,d$ the worst envelope peaks at $k+d$. A fixed pair can stay below that envelope, so this does not locate the best test length for every pair. The [two-device example](https://github.com/wglassly/MPI/blob/725525e7a2f7bcdf4e1191993b50573f3bb4f1ff/paper/mpi-v0.3.pdf#page=8) attains all prefix bounds. With $B=d=4$, histories of four measurements cost the same on either device. Each unknown degree-five curve needs six distinct points. For requests to A, both agents pay for the first two measurements. Only the agent trained on B still pays for measurements three through six. Later both pay only for delivery.

## 15. Does long-run agreement follow from free copying alone?

With the same opportunities and a one-time simulation, the cumulative difference between **optimal** continuation costs is at most $d$. If the mandatory bill grows without bound, the full ratio tends to one. The statement need not hold for arbitrary fixed policies. Deadlines, forgetting, or access restrictions may also prevent the simulation. Holding temporary results for one question as in §28 is a different retention rule.

The sharper horizon formula needs an additional property. A bill of $a$ units can be witnessed by $a$ independent requests. The license example in §8 breaks it. Any $k$ of $k+1$ functions can be covered by one license. A plug-in bought by one credential holder covers all functions at once. The other needs two purchases for the entire batch, yet every pair costs only one when $k\ge2$. The general simulation bound survives.

## 16. Does one bit of sufficient knowledge cost one read?

No. Let the input be uniform on $\{0,1\}^n$. The first coordinate and the XOR of all coordinates each have two equally large fibers. Both require one stored bit and have entropy one bit. Acquiring the first coordinate costs one read. Acquiring parity costs $n$ on **every** input. If a path skipped coordinate $i$, flipping it would preserve both transcript and key while reversing the required answer.

The same proof works for the XOR of any nonempty set $S$ of coordinates. At identical output entropy and state count the optimum takes every integer value from 1 to $n$. A decoder receives the key alone. If it could reread the history, the accounting would have to include those reads.

**Can both summaries be sufficient for the same task?** Yes. Permit either the first bit or full parity, and require the output to say which one it reports. Both encodings use the minimum two states. They cost 1 and $n$ respectively. The best two-state encoder for this particular task still costs 1. A lower bound for one named key need not apply to another optimal key.

[Proposition 10.1](https://github.com/wglassly/MPI/blob/725525e7a2f7bcdf4e1191993b50573f3bb4f1ff/paper/mpi-v0.3.pdf#page=10) adds computation to the hitting-set criterion in §9. For each action menu hitting every optimal set, find the cheapest tree that selects an acceptable entry. Minimize over menus fitting the state budget. Relabeling leaves in either direction preserves every query trace. This is the cost of reaching the interface of §20.

## 17. Can one extra state reduce the best possible acquisition cost?

Yes, even with a single fixed decision problem. For $n\ge3$, give each input two acceptable actions. One reports parity. The other reports which prefix class contains the input.

| First bits | Acceptable prefix action | Required reads for this route |
| --- | --- | ---: |
| 0, followed by anything | $C_0$ | 1 |
| 10 | $C_1$ | 2 |
| 11 | $C_2$ | 2 |

Each prefix class contains both parities. If the decoder omits either parity action, it must offer all three prefix actions. Thus **every** two-state lossless implementation must recover parity. With three states the prefix rule works. Its read count is optimal even with unlimited storage. Flipping the first bit changes both acceptable actions. When the first bit is 1, flipping the second does too.

For uniform inputs, minimum expected reads fall from $n$ to $3/2$. Worst-case reads fall from $n$ to 2. At unit read cost and a charge $\lambda$ for each bit of fixed-width terminal storage, the optimum is

$$
\min\{n+\lambda,\ 3/2+2\lambda\}.
$$

The programs tie at $\lambda=n-3/2$. For $n=8$ that is 6.5 read units per bit. With worst-case reads the switch is at $n-2$. This example uses ties in the downstream decision. If every input has a unique optimal action, outputting that action's index already gives a minimum-state code with the original query trace.

See [Theorem 10.2](https://github.com/wglassly/MPI/blob/725525e7a2f7bcdf4e1191993b50573f3bb4f1ff/paper/mpi-v0.3.pdf#page=11), [the Lean proof](../proofs/MPI/EncoderCost.lean) and the [independent enumeration](../experiments/encoder_cost.py).

## Reproduction and proof boundary

Run `python3 scripts/check.py` from the repository root. It regenerates the CSV, checks the arithmetic and passes the numerical inputs to Lean. Run `python3 experiments/robustness.py` for the curve and reuse checks alone.

| Question | Proof file and selected declarations |
| --- | --- |
| 2–4 | [Robustness](../proofs/MPI/Robustness.lean) · exact_invariance, mixture_floor, panel_radius, explicit_flip, price_radius |
| 2–6 | [CredalAudit](../proofs/MPI/CredalAudit.lean) · column_scale, score_test, split_panel, uniform_maximin, peano_crossing, signed_contrasts |
| 6–7 | [Robustness](../proofs/MPI/Robustness.lean) · pooled_credit, deadline_identity |
| 7–8 | [Deadline](../proofs/MPI/Deadline.lean) · recover_at_boundary, sharp, finite_setup_limit |
| Opening example | [TestMenu](../proofs/MPI/TestMenu.lean) · actual, identified_iff, witness |
| 9 | [OneCopy](../proofs/MPI/OneCopy.lean) · one_lower, one_upper, exact_bits. [ATGSeparation](../proofs/MPI/ATGSeparation.lean) · finite_tests, unbounded, transfer, supply_control |
| 10 | [MPIRepresentation](../proofs/MPI/MPIRepresentation.lean) and [ATGScore](../proofs/MPI/ATGScore.lean) · Laws.order_only, Laws.audit_iff_half, squareFails, main, robust |
| 11 | [MPIFullCost](../proofs/MPI/MPIFullCost.lean) · directed, proof_exact, sharp_two |
| 12 | [MPIResourceCone](../proofs/MPI/MPIResourceCone.lean), [MPIWireTests](../proofs/MPI/MPIWireTests.lean) and [MPIPooled](../proofs/MPI/MPIPooled.lean) · prices, all_rays, pooled_max |
| 13–15 | [MPIReusable](../proofs/MPI/MPIReusable.lean) and [MPIReusableSharp](../proofs/MPI/MPIReusableSharp.lean) · price_duality, symmetric_bound, sharp, persistent |
| 16–17 | [EncoderCost](../proofs/MPI/EncoderCost.lean) · risk_iff, menu_iff, separation, Ties.frontier, Ties.switch |

Lean checks the discrete certificates and the uniform cutoff argument under explicit hypotheses. The real power law, real-weight derivations, monotone convergence and the infinite example are mathematical arguments in the [paper](https://github.com/wglassly/MPI/blob/725525e7a2f7bcdf4e1191993b50573f3bb4f1ff/paper/mpi-v0.3.pdf). Python checks the implementation counts, rational curve coefficients and endpoint comparisons. See the [proof index](../proofs/README.md) for the exact scope.
