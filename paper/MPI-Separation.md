# Three forms of reuse and the price of optional checks

[Proofs](../proofs/MPI/KRLSeparation.lean) · [Optional verification](../proofs/MPI/DFAWitness.lean) · [Compulsory verification](MPI-DFA-Prices.md)

The first example proves sufficiency. See the [deletion theorem](MPI-Necessity.md) for necessity with the other two permissions retained. A single task family gives three unbounded savings. We first hold the judgments and inference rule fixed. Each comparison changes one permission. We then hold a binary language class and request list fixed and vary the price of local feedback. The second experiment explains why a comparison of learning algorithms must specify how they obtain evidence.

## 1. Three unbounded ratios on the same requests

The source is judgment $0$. There is one rule schema with two premise slots,

$$
(i,i) \longrightarrow i+1.
$$

A paid inference costs one. Each of $q$ requests needs judgment $n$ and incurs one delivery event. An answer to a request does not serve as free input to the next one. Three permissions determine the admissible histories.

- **K** starts the service phase with a prepared proof of $n$. We charge the complete derivation once under the selected reasoning model. The prepared library is read-only.
- **R** lets two premise slots point to one earlier occurrence within a derivation. With separate trees each slot needs its own subderivation. Temporary pointers expire at delivery.
- **L** permits a cold solver to write the derived endpoint to the persistent library for one extra event, after any request. It can always decline. A write makes the endpoint available to every subsequent request.

Thus K controls the initial library, R controls sharing inside a proof, and L controls updates across proofs. Both representations use precisely the displayed schema. The two slots are occurrences, so silently replacing the premise list by a set would change the model.

**Theorem 1 (single-permission sufficiency).** Write $W_0(n)=2^n-1$ and $W_1(n)=n$. For $n\ge 1$ and $q\ge 2$, the exact minima including setup, writes and delivery are

| Initial library | Within a proof | Online storage | Minimum bill |
| --- | --- | --- | --- |
| Cold | $R$ | Reset | $q(W_R(n)+1)$ |
| Prepared | $R$ | Either | $W_R(n)+q$ |
| Cold | $R$ | May install | $W_R(n)+1+q$ |

**Proof.** Tree size satisfies $T_0=0$ and $T_{i+1}=2T_i+1$. In a shared proof each paid line increases the largest available judgment by at most one. Taking one step at each level attains the bound in the sequential calculus of [ProofDag](../proofs/MPI/ProofDag.lean). Repetition with reset multiplies the single-request bill. Preparation pays the derivation once. A cold run either writes after its first answer or pays for another cold derivation. The latter costs at least one additional event. Writing immediately therefore attains the lower bound, allowing ties. The argument allows arbitrary postponement. For a single cold request it is optimal to skip the write.

Taking $q=n$ gives the four bills

| Permission changed | Full bill | At $n=16$ |
| --- | ---: | ---: |
| None | $n2^n$ | 1,048,576 |
| K alone | $2^n-1+n$ | 65,551 |
| R alone | $n(n+1)$ | 272 |
| L alone | $2^n+n$ | 65,552 |

For **every** natural factor $f$, the **same** $q=n=2f+4$ makes the baseline strictly more expensive than $f$ times each of the other three bills. For K and L use $n>2f$ and $n<2^n$. For R use $f(n+1)<n^2\le 2^n$. [`MPI.KRL.separation`](../proofs/MPI/KRLSeparation.lean) proves the quantifiers, the three strict inequalities and attainment against all legal runs.

**What the comparison identifies.** The effects need not add. Once K is available, permitting L saves exactly zero in this example. At cold start, permitting L saves $(q-1)W_R(n)-1$. K and L alone differ by just the write fee. Even very large single-intervention effects do not give unique attribution from a total bill. Here learning means retaining a derived lemma. Discovery of an unknown rule needs an observation model.

## 2. The same DFA class and the same request list at every price

Fix a known state cap $s$, alphabet size $D\ge2$ and initial state 0. Request **all** words of length at most $s-2$ once, in the recursive order of [`stream`](../proofs/MPI/DFASeparation.lean), including the empty word. The length is

$$
m=1+D+\cdots+D^{s-2}.
$$

The learner delivers exact binary answers. An arbitrary word label costs $u>0$. Alternatively a local check on the current word costs $v\in[0,u]$, plus $u$ on a wrong guess. A check reveals the actual bit. Known answers can be delivered freely. Computation and storage are free. There is no mandatory charge per request. The [compulsory-check model](MPI-DFA-Prices.md) instead charges a check on every request and varies the failure fee separately. Here we measure the entire acquisition bill.

**Theorem 2.** Let $J$ be the minimax expected acquisition bill. Choose $2^{k+1}\le s <2^{k+2}$ and put $B=2^k(D-1)k$. Then

$$
\max\{mv,Bu/2\}\ \le J\ \le
\min\{mu,mv+((k+2)sD+s)u\}.
$$

Consequently for $s\ge4$, uniformly in $0\le v\le u$,

$$
J=\Theta(mv+uDs\log_2 s).
$$

The purchase-only optimum is exactly $mu$. Free checks reduce the optimum to order $uDs\log_2 s$. For any fixed positive $v/u$ the bill is again of order $mu$. With $D$ fixed, the exponential dependence on $s$ comes from the stream length. The crossover $v/u\asymp Ds\log s/m$ locates the transition to the information floor. Savings can grow without bound even above this crossover. For example $v/u=1/s$ saves a factor of order $s$ on this stream. At $D=2$, $s=16$, $u=1$ there are 32,767 requests. Free checks cost between 12 and 176 in the finite bounds above. Purchase-only service costs exactly 32,767. These are bounds on information charges. The voting policy enumerates exponentially many tables.

### Proof

**The floor from certification.** The all-zero machine and the machine accepting just $w$ agree everywhere else. The latter fits in $|w|+2$ states using one state for each matched prefix and one dead state. Along the zero path an exact policy must observe each requested word at least once at price at least $v$. At $v=u$, purchasing every word attains the lower bound. Removing the option to check preserves that optimum.

**The floor from independent bits.** Put $n=2^k$. Use $n$ selector states and $n$ decoder states. Letter zero advances the selector with saturation at $n-1$. Each nonzero letter $a$ from selector $i$ enters a decoder whose index packs $k$ independently chosen bits. Every further letter shifts that index right. The decoder emits its low bit. The word $0^i a 0^t$ reads bit $t$ of entry $(i,a)$ for $0\le t<k$. Its length is at most $n+k-1\le 2n-2\le s-2$. Every other probe also reads at most one such bit, or returns a constant.

Pair two assignments differing only in coordinate $j$. Correct outputs on its witness force a first distinguishing observation. A purchase costs $u$ on both paths. A check fails on one of them. The two paths together pay at least $u$ to that coordinate. A single observation cannot be charged to distinct coordinates. Averaging over the Boolean cube gives $Bu/2$, and averaging over seeds selects a single hard target before the seed is drawn. The zero target and this target can differ, which is why the two lower bounds combine by maximum.

**Upper bound.** Vote among the $s^{Ds}2^s$ labeled tables consistent with the checked answers. A mistake at least halves the pool, which always contains a correct table. Since $s\le 2^{k+2}$, at most $(k+2)sD+s$ mistakes occur. Alternatively purchase every label. The policy choice uses the public horizon and prices.

### Formal scope and reproduction

- [Feedback](../proofs/MPI/Feedback.lean) defines finite adaptive trees with arbitrary purchases, guesses and leaf outputs. The lower bound gives the learner the entire request list, arbitrary local checks even off the list, and delayed delivery. This relaxation includes every finite online strategy after fixing its tape. The two explicit upper policies process requests in order. A binary check provides the current answer immediately.
- [DFASeparation](../proofs/MPI/DFASeparation.lean) proves the short-word coverage, singleton construction and upper bound using the [existing machine enumeration](../proofs/MPI/DFAVote.lean). [DFAWitness](../proofs/MPI/DFAWitness.lean) proves the selector semantics, arbitrary-probe property, common-stream bounds and purchase endpoint in `MPI.Optional.separation` and `MPI.Optional.paid_endpoint`. The alphabet in Lean is `d+1`.
- The Lean statements use integer prices after clearing denominators and finite lotteries with multiplicities. They give finite inequalities. The asymptotic estimate follows from $s/4<2^k\le s/2$ and $k=\Theta(\log s)$. For arbitrary random tapes the identical finite-cube lower bound integrates seed by seed. For real prices the same pathwise charges and voting proof apply.

Run `python3 scripts/check.py --extended` with Lean 4.19.0. The audit requires both separation theorems and checks dependencies of all imported theorem declarations.
