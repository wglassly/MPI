# When preparation, proof sharing and learning are each necessary

[Deletion theorem](../proofs/MPI/KRLNecessity.lean) · [Priced feedback](../proofs/MPI/PricedReuse.lean) · [Finite checks](../experiments/krl_necessity.py) · [Earlier sufficiency result](MPI-Separation.md)

The [unified additive theorem](MPI-KRL-Unified.md) gives a separate numerical task with the same simultaneous deletion property and a completeness proof for the very same machine. The certificate costs below belong to the tagged experiment.

**Result.** For every integer factor $f\ge0$ there is one task law with a positive full bill and

$$
fJ_{KRL}<\min\{J_{RL},J_{KL},J_{KR}\}.
$$

Each bill is an attained optimum. The lower bounds apply to all admissible policies. The factor is simultaneous across the three deletions. The example uses a time-limited observation. Keeping it available online makes the loss from deleting K exactly zero.

## 1. Why the observation window matters

The [earlier model](MPI-Separation.md) studies reuse before service (K), within a proof (R) and between deliveries (L). It measures what each permission can do alone. In that model a cold solver with L can reproduce the entire preparation during the first request and write the result once. For positive depth and at least two requests, [`replay`](../proofs/MPI/KRLNecessity.lean) gives $J_{RL}=J_{KRL}+1$. Increasing proof length increases both bills.

More generally, if all preliminary events can be replayed at the same prices before the first answer, and their complete output can then be installed for $w$, the simulation costs at most $J_{KRL}+w$. An unbounded ratio needs some failure of that simulation. In this experiment the information available at the two times differs. Even the one early read is charged.

## 2. A single service experiment

Fix $m\ge1$ hidden binary coordinates, a chain depth $n\ge1$, $N\ge1$ tags and $q\ge2$ deliveries. Set the hidden vector $x$ before drawing a uniform tag $j$ independently of $x$ and of the learner's coins. The first answer must include the parity of $x$ and a certificate for $(j,n)$. Each subsequent delivery requires a certificate for the same judgment. The parity is needed only once. Each delivery costs one.

1. **Preparation K.** Before the tag is drawn, a snapshot reports the parity for one read. It expires at the tag draw. A prepared solver may also choose a separate depth $a_i\in[0,n]$ for every tag, paying for one proof of each chosen prefix. The library is sealed before the draw. With K removed, all depths are zero and the solver misses the snapshot.
2. **Reasoning R.** Each tag has a free source $(i,0)$ and its own rule with two premise slots $(i,h),(i,h)\to(i,h+1)$. Each rule application costs one. R permits the two slots to point to the same occurrence. Otherwise each slot needs a separate subtree. The rule applies both during preparation and during service. Prefixes are separate proofs, one per tag, with no shared rule across tags.
3. **Service and learning L.** Reveal $j$. The solver can always recover the parity through adaptive coordinate reads at unit price. The stored depth for $j$ leaves a chain of depth $n-a_j$. Temporary proofs expire at delivery. L may install the completed endpoint after any delivery for one event. The installation is optional. It cannot help with the first proof.

All information charges concern the observation channel. Evaluating a Boolean function of already read bits is free. Inference charges concern the separate certificate calculus. Raw queries cannot certify a proof, and the proof rules cannot inspect $x$. The time restriction on L prevents intermediate online writes from implementing R before the first delivery.

The formal key strategies either use the exact snapshot or use an adaptive decision tree selected by the revealed tag. Once the parity is known, further probes convey no information about the independent tag or any proof. The exact lower bound holds for every $x$ after averaging over $j$, even if the library is chosen using the snapshot. Randomization preserves it by averaging. The attaining strategy has the same cost on every tag.

## 3. An exact reuse formula

Let $W_1(d)=d$ and $W_0(d)=2^d-1$. The [proof recurrence](../proofs/MPI/KRLSeparation.lean) counts sharing inside a single derivation. Define the residual service cost

$$
S_{R,L}(d,q)=q+
\begin{cases}
q W_R(d),&L=0,\\
\min\{q W_R(d),W_R(d)+1\},&L=1.
\end{cases}
$$

At depth zero there is nothing to install. At positive depth immediate installation is optimal when permitted, allowing ties. Delaying either changes nothing or incurs another cold run.

Write $\kappa=1$ when a snapshot is available and $\kappa=m$ otherwise. Any adaptive exact coordinate tree must inspect every coordinate on every run, since flipping an unread bit changes parity while preserving its path. The matching scan reads each coordinate once. The proof reuses [`EncoderCost.need_all`](../proofs/MPI/EncoderCost.lean).

**Theorem 1 ([`formula`](../proofs/MPI/KRLNecessity.lean)).** With $A_K=\{0,\ldots,n\}$ when K is available and $A_K=\{0\}$ otherwise,

$$
\boxed{J^*_{KRL}=\kappa+\min_{a\in A_K}
\left[NW_R(a)+S_{R,L}(n-a,q)\right].}
$$

An arbitrary preparation profile pays at least

$$
\kappa+\frac1N\sum_{i=0}^{N-1}
\left[NW_R(a_i)+S_{R,L}(n-a_i,q)\right].
$$

Every summand is bounded below by the same scalar minimum. Preparing a minimizing depth on every tag attains equality. This derives symmetry from optimality even when individual depths are unrestricted. It also accounts for a choice the all-or-nothing argument misses, namely preparing short prefixes on every tag.

For publicly known nonuniform probabilities $p_i$, the same argument gives $\kappa+\sum_i\min_{a\in A_K}[W_R(a)+p_i S_{R,L}(n-a,q)]$. The nonuniform extension is a hand consequence. The Lean theorem uses uniform tags and clears the denominator $N$.

## 4. Simultaneous deletion

Set $m=N=n^2$, $q=n$ and $n\ge4$. [`bills`](../proofs/MPI/KRLNecessity.lean) yields

| Available permissions | Optimal total bill | $n=16$ |
| --- | ---: | ---: |
| K, R, L | $2n+2$ | 34 |
| R, L | $n^2+2n+1$ | 289 |
| K, L | $1+\min_a[n^2(2^a-1)+S_{0,1}(n-a,n)]$ | 7,953 |
| K, R | $n^2+n+1$ | 273 |

The full solver buys the snapshot, waits for the tag, shares the first proof, installs it and pays for all deliveries. Without K it must read $n^2$ coordinates. Without L, a level of advance work on each candidate costs $n^2$ and saves only $n$ subsequent applications in expectation. Without R, a zero prefix costs $2^n+n$ for service, and any positive common prefix costs at least $n^2$ before the deliveries. The scalar minimum therefore gives $J_{KL}\ge n^2+n+1$. This lower bound survives a relaxation granting any positive prefix for one event per touched tag.

In fact $J_{KL}=\Theta(n2^{n/2})$ in this prefix model. Apart from an additive $n+1-n^2$ and a one-event correction at $a=n$, the objective is $n^2 2^a+2^{n-a}$. Its geometric mean provides the lower bound, and rounding $n/2-\log_2 n$ to a neighboring integer gives the upper bound. This asymptotic refinement is by hand. [`example16`](../proofs/MPI/PricedReuse.lean) checks all 17 possible depths, with the optimum at $a=4$.

Taking $n=2f+4$ proves the three strict inequalities in [`necessity`](../proofs/MPI/KRLNecessity.lean). The [stable control](../proofs/MPI/KRLNecessity.lean) is stronger than a comparison of rates. With the snapshot still readable at the first request, $N\ge2$ and both R and L enabled, either setting of K costs exactly $n+q+2$.

## 5. What changes when feedback arrives before preparation?

Replace the parity field by the [DFA equality game](MPI-DFA-Prices.md#the-exact-cost-of-a-hidden-digit). The hidden digit is the proof tag itself. A word tests one candidate or returns a fixed bit. A purchase costs $P$ and a failed prediction costs $F$. Subtract the common compulsory check fees. For $t$ distinct requested candidates let

$$
D_N(t)=\frac1N\sum_{i=\max(2,N-t+1)}^N\min(iP,F).
$$

**Theorem 2 ([`priced_reuse`](../proofs/MPI/PricedReuse.lean)).** Seal the library before any private feedback. After the tests the tag is public for proof service. The exact joint optimum is

$$
D_N(t)+\min_{a\in A_K}\left[N W_R(a)+S_{R,L}(n-a,q)\right].
$$

The proof applies the arbitrary-probe digit lower bound and its attaining policy to the same uniform tag as the library bound. The optimal query policy and library profile can run together. A label never pays for a proof event. This is an exact composition with the finite digit calculation used in the DFA lower bound. The many-digit packing and threshold policy in the [full price law](MPI-DFA-Prices.md) require their own arguments.

**Theorem 3 ([`timing`](../proofs/MPI/PricedReuse.lean)).** Now test all $N$ candidates, enable K and R, disable L and suppose $N\ge qn$. Change just the order of feedback and library preparation.

| When the library is sealed | Optimal bill above compulsory checks |
| --- | ---: |
| Before the tests | $D_N(N)+qn+q$ |
| After the tests | $D_N(N)+n+q$ |

The checked transcript identifies the unique positive candidate. The later solver prepares its proof alone. Preparing depth $a$ for the correct tag and finishing every request costs at least $a+q(n-a)+q\ge n+q$. The lower bound holds even for arbitrary maps from the full checked transcript to libraries. The earlier solver faces the uniform depth minimum. Both pay exactly the same information optimum. The saving is **$n(q-1)$**. At $n=q=16$, $N=256$, this is 240 events.

These experiments hold the rule costs and use counts fixed. The information available when the solver commits to a library changes the optimal reconstruction count. A general sum over edges must optimize over policies respecting that information order. The formula above covers disjoint charges and compatible policies. Shared events or information bought during preparation require a joint optimization.

## Reproduce

Run `python3 scripts/check.py --extended` with Lean 4.19.0. The two formal modules use the repository's existing proof, decision-tree and DFA machinery. [The finite checker](../experiments/krl_necessity.py) enumerates asymmetric depth profiles and compares them with the scalar reduction for 640 parameter choices. It also checks the deletion and timing arithmetic at 125 depths.
