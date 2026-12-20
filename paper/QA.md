# MPI v0.12 · Questions about the definition

**haodi li and GPT** · Technical supplement · 21 December 2026

[Revised paper](mpi-v0.12.pdf) · [Source](mpi-v0.12.tex) · [Fixed v0.1 snapshot](https://github.com/wglassly/MPI/tree/9ff45c3af18b651e602cb254b835ddd05d2a1f2b) · [Proof index](../proofs/README.md) · [Experimental data](../results/krl.csv)

**What does the score establish?** It tells us how close a program comes to the least expensive way of solving a specified family of tasks. A claim about intelligence across environments needs an account of which environments, resources and programs the comparison covers.

In the five panels of §14, the Integrated policy scores **100% at equal weights** and **at least 97.71% under every weighting**. Yet a competitor can beat it. The distinction between a high score and first place is central to this supplement.

| Parameter in §§16–20 | What varies | What stays fixed |
| --- | --- | --- |
| Weight range $\rho$ | Relative frequencies of episode types | Conditional bills and reference masses |
| Reuse horizon $m$ | Uses of one paid library | Peano question marginals and training |
| Deadline $H$ | Cost cap on each run | Programs, verification and task law |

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

Thus 111 uniquely maximizes the guarantee even though it loses at some individual laws. With equal reference masses the threshold $223/46$ marks the end of the region where its guarantee equals one. The lower envelope in §17 gives the following values.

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

The four-way tie in §15 is especially sensitive. With setup count $B$ each named agent pays $38o+B(b-o)$. Memory, Computation, Learner and Integrated pay 4, 1, 6 and 10 setup steps, respectively. Among these agents Computation wins when setup is dearer, and Integrated wins when it is cheaper.

## 5. Can a score distinguish learning from precomputation?

A fixed program that pays 100 once and one per item scores $m/(100+m)$ against a reference costing $m$. It approaches one without learning. To measure transfer, keep the program, startup conditions, test questions and feedback rules fixed. Vary the training evidence, then compare the resulting frozen states on unseen items. A separate run permits online adaptation.

In the parity example of §11, early calibration costs 2,604 over 100 tests. Always guessing and correcting costs 3,000. Waiting for the first test's feedback and then calibrating costs 2,609. **396 steps** measure the saving against continued guessing. **5 steps** measure the value of having the information one test earlier. Section 14 adds a selector fee to the eight-policy experiment, which makes the Learner's stable bill 2,605.

### What if knowledge lasts longer at the same question frequencies?

Keep each question marginal uniform over the 90 Peano products. With one setup, 010 pays $1+22.5m$ in expectation and 011 pays $7+20.7m$. The extra six setup steps buy 1.8 per use. Comparing all eight bills makes 010 cheapest for one to three uses and 011 cheapest from use four onwards. The trained library stays fixed during testing.

| Protocol on the Peano grid | Relative score of 111 |
| --- | ---: |
| One shared setup across 90 questions | $1870/1909=97.96\%$ |
| Fresh setup per question, uniform mix | $2115/2799=75.56\%$ |
| Fresh setup per question, worst mix | $7/22=31.82\%$ |

The first change alters lifetime. The second allows all single-question laws, with the minimum attained at $1\times2$. A bound on the weight ratio cannot determine how long knowledge lasts.

## 6. Would Shapley values make the decomposition unique?

Yes, for a specified cooperative game and attribution axioms. The [Shapley uniqueness theorem](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf#page=218) concerns credit assigned to an observed set function. In §12, observing only the best subset of each allowed set can erase the sign of the underlying three-way contrast. Attribution cannot recover those missing interventions.

Take the **forced** net gains $G(S)=J_{000}-J_S$ on the pooled panels. The bill includes setup and online adaptation. For each flag, average its marginal contribution over all six orders of the three flags. Compare this average with the loss when disabling a flag in 111.

| Diagnostic, in steps | Knowledge | Reasoning | Learning | Total |
| --- | ---: | ---: | ---: | ---: |
| Shapley | $6721/6$ | $7858/6$ | $17965/6$ | 5,424 |
| Removal from 111 | 177 | 1,012 | 1,952 | 3,141 |

The 177 steps are exactly the advantage over 011. Shapley averages the effect of knowledge across different starting points. Section 14 reports ordered gross savings and separately tracks setup and adaptation.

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

**A sufficient condition from paid setup.** Suppose every failing program fails with positive probability. Require a deterministic setup lower bound $B_a\le T_a$ and only finitely many candidates at or below each setup budget $b<j$. Theorem 20.1 then gives

$$
\lim_{H\to\infty}\inf_a\mathbb E\min(T_a,H)=j.
$$

For $H>b$ only programs with $B_a\le b$ can stay at or below $b$. Each of these finitely many programs eventually exceeds $b$ by monotone convergence. Take the largest threshold, then let $b$ approach $j$. A positive minimum price per symbol of a full private description over a finite alphabet suffices. An instruction carrying an arbitrarily large literal for free may violate this condition.

There may be no finite horizon attaining the limit. In the same geometric environment, one always-correct policy with runtime $k$ has mean 2 and capped mean $2-2^{1-H}$ at every positive integer $H$. Failing only on a null world would also escape an expectation-based test. The recovery theorem concerns a fixed law.

## 9. Can every pair of outputs miss a cost gap?

**Yes.** Give three sites a fixed supply of a tensor and charge only for additional pairwise wires. A test can ask for any finite matrix at any two sites. Theorem 21.1 gives two supplies with identical answers to every such feasibility test at every budget. A single three-site request separates their optimal bills by an arbitrarily large amount per copy.

Take $d=2^{16}$. The first supply is $n$ copies of the diagonal $D_d$. The second is $n$ copies of the little Coppersmith–Winograd tensor $U_d$ in [§21](mpi-v0.12.pdf#page=21). Each run begins with its own supply. Local linear maps are free. If the new wires have widths $w_i$, the whole-bit cost is $\lceil\log_2\prod_i w_i\rceil$.

| Test | Diagonal supply | Sparse supply |
| --- | --- | --- |
| Any two-site matrix at capacity $b\ge 1$ over a field | Feasible exactly up to rank $bd^n$ | Same criterion, including routes through the unused site |
| One label of $15n$ bits shared by all three sites | 0 new bits | At least $4n+1$ new bits |
| Same label after doubling the number of supplied copies | 0 new bits | 0 new bits |

**Why do all pair tests tie?** Contracting the third site of either supply can produce the same identity matrix up to an invertible local map. A single direct wire then realizes every allowed factorization. Equal ranks across cuts alone would not establish this.

**Why does doubling work?** One sparse copy supplies a wire between sites A and B. A second supplies a wire between B and C. Site B keeps equal labels, leaving enough shared labels for the target. This construction concerns independent tensor factors. Section 3 allows repeated citations of a stored proof. Transferring the gap to a reusable library would require a rule specifying what each call supplies.

**Where does arithmetic tensor geometry enter?** [Arithmetic tensor geometry, §1.2](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) supplies the example. Lean proves the exact separation by eliminating slices. For simultaneous norm and divisibility errors, §22 uses the spectral estimate of Corollary 1.2. Lean verifies the transfer from a wire bound, while the analytic estimate is external.

## Reproduction and proof boundary

Run `python3 scripts/check.py` from the repository root. It regenerates the CSV, checks the arithmetic and passes the numerical inputs to Lean. Run `python3 experiments/robustness.py` for the curve and reuse checks alone.

| Question | Proof file and selected declarations |
| --- | --- |
| 2–4 | [Robustness](../proofs/MPI/Robustness.lean) · exact_invariance, mixture_floor, panel_radius, explicit_flip, price_radius |
| 2–6 | [CredalAudit](../proofs/MPI/CredalAudit.lean) · column_scale, score_test, split_panel, uniform_maximin, peano_crossing, signed_contrasts |
| 6–7 | [Robustness](../proofs/MPI/Robustness.lean) · pooled_credit, deadline_identity |
| 7–8 | [Deadline](../proofs/MPI/Deadline.lean) · recover_at_boundary, sharp, finite_setup_limit |
| 9 | [ATGSeparation](../proofs/MPI/ATGSeparation.lean) · finite_tests, unbounded, transfer, supply_control |

Lean checks the discrete certificates and the uniform cutoff argument under explicit hypotheses. The real-weight derivations, monotone convergence and the infinite example are mathematical arguments in the [paper](mpi-v0.12.pdf). Python checks the implementation counts, rational curve coefficients and endpoint comparisons. See the [proof index](../proofs/README.md) for the exact scope.
