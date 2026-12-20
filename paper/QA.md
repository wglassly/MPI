# MPI v0.1 · Questions about the definition

**haodi li and GPT** · Technical supplement · 21 December 2026

[Original paper](mpi-v0.1.pdf) · [Fixed v0.1 snapshot](https://github.com/wglassly/MPI/tree/9ff45c3af18b651e602cb254b835ddd05d2a1f2b) · [Lean proofs](../proofs/MPI/Robustness.lean) · [Experimental data](../results/krl.csv)

**What does the score establish?** It tells us how close a program comes to the least expensive way of solving a specified family of tasks. A claim about intelligence across environments needs an account of which environments, resources and programs the comparison covers.

In the five panels of §14, the Integrated policy scores **100% at equal weights** and **at least 97.71% under every weighting**. Yet a competitor can beat it. The distinction between a high score and first place is central to this supplement.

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

## 3. What can we say without picking a task distribution?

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

The comparison set contains all eight policies, including the four controls. Integrated attains its floor at $342/350=171/175$. This gives a distribution-free guarantee **within the chosen five panels**. A new task, a finer partition, different prices or a stronger competitor can change it. If cross-panel learning is allowed, the object to evaluate is the whole sequence.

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

### Changing phase prices

Keep equal panel weights and reprice the recorded traces. Let $b,o>0$ price one setup event and one online event. Integrated pays $273b+7259o$. The limiting rival is 000, at $12956o$. Checking all eight gives a second exact condition for Integrated to remain among the winners,

$$
\frac{b}{o}\le\frac{5697}{273}\approx20.868.
$$

This calculation holds the policies fixed. It does not allow recompilation or simultaneous weight changes. The two sensitivity bounds refer to separate experiments.

The four-way tie in §15 is especially sensitive. With setup count $B$ each named agent pays $38o+B(b-o)$. Memory, Computation, Learner and Integrated pay 4, 1, 6 and 10 setup steps, respectively. Among these agents Computation wins when setup is dearer, and Integrated wins when it is cheaper.

## 5. Can a score distinguish learning from precomputation?

A fixed program that pays 100 once and one per item scores $m/(100+m)$ against a reference costing $m$. It approaches one without learning. To measure transfer, keep the program, startup conditions, test questions and feedback rules fixed. Vary the training evidence, then compare the resulting frozen states on unseen items. A separate run permits online adaptation.

In the parity example of §11, early calibration costs 2,604 over 100 tests. Always guessing and correcting costs 3,000. Waiting for the first test's feedback and then calibrating costs 2,609. **396 steps** measure the saving against continued guessing. **5 steps** measure the value of having the information one test earlier. Section 14 adds a selector fee to the eight-policy experiment, which makes the Learner's stable bill 2,605.

## 6. Would Shapley values make the decomposition unique?

Yes, for a specified cooperative game and attribution axioms. The [Shapley uniqueness theorem](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf#page=218) concerns credit assigned to an observed set function. In §12, observing only the best subset of each allowed set can erase the sign of the underlying three-way contrast. Attribution cannot recover those missing interventions.

Take the **forced** net gains $G(S)=J_{000}-J_S$ on the pooled panels. The bill includes setup and online adaptation. For each flag, average its marginal contribution over all six orders of the three flags. The resulting credits in steps are

| Knowledge | Reasoning | Learning | Total |
| ---: | ---: | ---: | ---: |
| $6721/6$ | $7858/6$ | $17965/6$ | $5424$ |

These credits sum to $12956-7532$. Section 14 instead reports ordered gross savings and separates setup and adaptation. The two calculations answer different questions. Even a unique allocation across switches cannot distinguish two internal implementations with identical responses to every permitted intervention.

## 7. Should one failure erase all credit?

The original contract requires correctness in every admissible world. For fallible systems, report the probability of a verified answer by each budget. Let $T_A$ count all costs through first verified success, including setup and any permitted retries. Set $T_A=\infty$ if success never occurs. For integer costs and positive integer deadline $H$, define

$$
F_A(s)=\Pr(T_A\le s),\qquad
J_A^{(H)}=\mathbb E[\min(T_A,H)]=\sum_{s=0}^{H-1}(1-F_A(s)).
$$

The sum counts the time before success on each run, capped at the deadline. A failure consumes the full allowance even if the solver gives up early. For example, if successes arrive at step 10 and the deadline is 100, success rates of 99% and 50% yield expected losses of 10.9 and 55. Report $F_A$ alongside any relative score. If every agent fails by the deadline, all capped bills equal $H$ and their ratios misleadingly equal one.

**Recovery of the original optimum.** Consider deterministic programs on finitely many worlds, each with probability at least $\mu_{\min}>0$. Suppose the original all-correct optimum is $0<j<\infty$. If $H>j/\mu_{\min}$, the minimum capped cost is exactly $j$, even when failing programs can compete. A single world taking at least $H$ contributes more than $j$ to the expectation. Every other program succeeds everywhere without clipping. The original optimum is still feasible.

This argument uses a uniform lower bound on the probability of a failed or clipped path. With arbitrary randomization, a small failure probability can escape that bound. For partial answer quality one can separately track expected best verified utility by budget. The recovery proof here covers binary verification.

## 8. What would a broader definition require?

One candidate object is a family of success curves. For a program fixed before the experiment, write

$$
\mathcal I_A(\mathcal T,\mathcal U,b,h)
=\Pr\bigl(T_A\le b\mid h,\mathcal T,\mathcal U\bigr).
$$

Here $h$ is the training history, and $T_A$ includes its acquisition cost when the full bill is scored. To isolate transfer, compare controlled histories on a common test law and report the training bill separately. The conditional curve alone cannot establish a causal effect of training.

A scalar score summarizes part of that family. Two choices remain open. Which task transformations preserve the comparisons we care about? Which changes of representation, pricing and prior knowledge are admissible? A theory of reductions between tasks could help constrain both choices.

### Reproduction and proof boundary

Run `python3 scripts/check.py` from the repository root. The check regenerates the benchmark, verifies the numerical claims against the CSV and asks Lean to compare the data with the constants in the [formal supplement](../proofs/MPI/Robustness.lean).

| Question | Lean declarations in namespace MPIRobustness |
| --- | --- |
| 2 | exact_invariance, reversal |
| 3 | mixture_floor, panel_floor |
| 4 | box_exact, panel_radius, explicit_flip, price_radius, tie_fragility |
| 6 | pooled_credit |
| 7 | deadline_identity, recover_optimum |

Lean checks the discrete versions. Rational mixtures can be represented by repeating panels. The recovery lemma uses a cutoff larger than the total hard bill on an expanded equal-mass list, a sufficient condition that can be stronger than the bound above. The general real-valued inequalities, limiting arguments and the interpretation of the experiments are given in prose. The original 15-module artifact remains available at the fixed snapshot above.
