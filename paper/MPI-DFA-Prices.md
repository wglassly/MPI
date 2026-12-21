# The price of a failed prediction

[Unit-price contract](MPI-Verified-Learning.md) · [Lean game](../proofs/MPI/DFAContract.lean) · [Digit pricing](../proofs/MPI/DFAPrice.lean) · [Checks](../experiments/dfa_prices.py)

Each binary request gets a compulsory check. The learner may buy the value of **any** word for price $P>0$, including the current word. A wrong first prediction triggers exact fallback at extra price $F>0$. The check reveals only whether the prediction on this request was correct. A repeated or preemptive lookup is charged when it uses the external channel. Local caching is free.

Let $Q$ count purchases, $M$ count failures, $r=F/P$, and $C$ count local steps on a fixed machine. The full bill at local price $\gamma$ is

$$
J=mv+P Q+F M+\gamma C .
$$

We first set $\gamma=0$ and measure the worst-case expected **excess over checks**, in units of $P$. Write $V$ for the infimum over policies that can serve every finite machine exactly without a size bound, with the supremum over fixed binary-output machines of at most $s$ states and fixed streams of $m$ words. The learner knows the alphabet and prices. The lower bound even allows advance knowledge of the stream and $s$. The upper policy is online.

## Price theorem

For $d\ge 2$, $s\ge16$ and $1\le r\le s$, with absolute constants,

$$
\boxed{V(m,d,s,r)=
\Theta\!\left(\min\!\left\{m,\frac{ds\,r\log_2 s}{\log_2(1+r)}\right\}\right).}
$$

For $0<r\le1$, the corresponding order is $r\min\{m,ds\log_2 s\}$ by the binary decoder and ordinary halving. At $r=1$ the state term is $ds\log s$. At $r=\sqrt{s}$ it is of order $ds^{3/2}$. At $r=s$ it is of order $ds^2$ **even with unlimited local computation**. These state terms are visible only once the horizon is long enough.

The [unit-price bounds](../proofs/MPI/DFAContract.lean) and the [single-digit optimum](../proofs/MPI/DFAPrice.lean) have Lean proofs. The following threshold algorithm, packed construction and asymptotic price theorem are mathematical proofs. We make no extrapolation beyond $r=s$.

### Upper bound from a vote with a purchase option

Keep all transition and output tables in the current doubling phase of the unit-price proof. Put $u=2\lceil\sqrt r\rceil$. Maintain the following policy in parallel with the actual submissions.

- If the minority fraction is at least $1/u$, buy the current answer and submit it.
- Otherwise guess the majority. Update on the verified label in either case. After exhaustion, double the state cap for the next word.

For nonempty updates, charge the drop of the natural logarithm of the candidate count. A purchase removes at least a $1/u$ fraction, dropping this potential by at least $1/u$. A failed guess leaves a fraction below $1/u$, dropping it by at least $\ln u$. Thus per unit of potential drop we spend at most $\max(u,r/\ln u)=O(r/\log(1+r))$. An emptying adds at most $r$ per phase. The number of tables at cap $j$ is $2^j j^{dj}$, and the sum of their log counts up to the first power of two at least $s$ is $O(ds\log s)$. There are at most $1+\lceil\log_2 s\rceil$ phases, so the emptying terms fit in the same bound. Call the resulting simulated bill $B$.

**Horizon guard.** A learner ignorant of $s$ can also guarantee the short-horizon cap. At request $t$, if a simulated guess could bring the actual cumulative bill above $2t$, buy instead. Still simulate the original guess using the revealed answer. Every step now preserves the cap. At the $j$th extra purchase, the cost before it is at most $B+j-1$, and adding $r$ would exceed $2t\ge2j$. Hence $j\le B+r$. Actual expenditure is at most $2B+r$, giving both bounds simultaneously. This guard uses neither the future length nor the target size.

### The exact cost of a hidden digit

Fix all other data and learner coins. One digit is uniform over $b$ values. Every word either has a fixed answer or asks whether the digit equals a particular value. Suppose $t\le b$ different values are tested by the stream. The minimum expected charge attributable to this digit is

$$
D_b(t)=\frac1b\sum_{j=\max(2,b-t+1)}^b\min(jP,F).
$$

An empty sum is zero. To prove the lower bound, follow the branch of successive negative responses for this digit. Count only the first test of each distinct candidate, including off-stream purchases. At the next new test with $j\ge2$ remaining possibilities, all $j$ reach that point under identical observations. An external probe costs $jP$ summed over those possibilities. A prediction fails on at least one of them, costing at least $F$ in that sum. A single remaining value is known. The stream forces at least the first $\min(t,b-1)$ distinct tests along the negative branch, irrespective of prefetching. Charges from positive branches can be dropped. Divide by $b$.

The matching learner waits for a fresh test. With $j\ge2$ possible values it buys when $jP\le F$ and otherwise predicts false. It knows the answer once a prediction or purchase reveals the digit, or when only one possibility remains. This also explains why the best action can change during a stream.

In Lean, `Price.digit` works by induction on arbitrary adaptive interaction trees, deleting a tested candidate from both the live and required lists. `Price.attain` constructs an attaining tree for a distinct test list. This argument permits the learner to use probes never requested by the stream.

### Packing many independent digits into an automaton

Let

$$
a=\lfloor\log_2(s/8)\rfloor,\quad n=2^a,\quad
h=\max(1,\min(a,\lfloor\log_2 r\rfloor)),\quad b=2^h,\quad
K=\lfloor a/h\rfloor .
$$

A binary selector of depth $a$ uses $2n-1$ states. After a leaf, each of the $d$ possible letters leads to a separately chosen register value $x\in\{0,\ldots,b^K-1\}$. Use $b^K$ shared register states. Letter 0 shifts $x$ to $\lfloor x/b\rfloor$. Letter 1 enters a shared matcher at state $b+(x\bmod b)$. The matcher has states $0,\ldots,2b-1$. At $j>1$ it requires the next letter to equal the low bit of $j$, then moves to $\lfloor j/2\rfloor$. State 1 alone accepts and any further letter kills the match. State 0 is the dead state. Invalid letters also enter state 0. The construction fits since $2n-1+b^K+2b\le5n-1\le s$.

To test one digit, enter the chosen register, shift the desired number of times, send 1 and give the $h$ bits of the candidate value low bit first. Every other word is either constant or another such equality test. Overshifting sees a constant zero digit. No probe tests two digits at once. The longest requested test has at most $a+1+K+h$ letters.

The $dnK$ digits are independent under uniform wiring. Request the first $b/2$ candidate tests for every digit, truncating to $m$ words or padding with empty words. For each digit condition on all other digits and the learner's coins. The preceding bound applies, and bills add without double counting. If a digit has $t\le b/2$ tests its expected charge is at least $t\min(bP/2,F)/b=tP/2$ because $b\le2r$. Averaging selects a fixed target before the learner's coins. Therefore

$$
V\ \ge\ \tfrac12\min(m,dnKb/2).
$$

Here $n>s/16$, $r/16\le b\le2r$, $a\ge(\log_2 s)/5$, $h\le\log_2(1+r)$ and $K\ge a/(2h)$. Substitution gives the claimed uniform lower bound. In particular its witness streams have logarithmic word lengths. The constants are deliberately loose.

### A matching polynomial-work regime

There is a tight polynomial-work consequence at the high-price end. Suppose $c s\le r\le s$ for a fixed $c>0$ and the maximum word length $L\ge1$ satisfies $\log_2 L=O(ds)$, which includes polynomial lengths. Buy the first $\lceil dr^2\rceil$ requests and then start the [observation table](MPI-Verified-Learning.md#a-polynomial-work-policy) on the remaining stream. The extra bill in query units after switching is at most

$
(d+1)s^2+(s-1)\lceil\log_2 L\rceil+r(s-1).
$

Before switching the cost is at most $m$. Once it switches, $m\ge c^2ds^2$, so the combined bound is $O(\min(m,ds^2))$. The packed lower bound gives the reverse inequality even for logarithmic lengths, provided the allowed length cap includes those witnesses. Thus the price-driven quadratic regime admits efficient attainment with no state bound or horizon supplied. This proof uses a time restriction and keeps the local work out of the charge.

## Where a computational separation would begin

At unit prices, fixing $d$ and allowing polynomial-length requests and sufficiently long polynomial horizons, the unknown interval for polynomial-work learners is between $\Omega(s\log s)$ and $O(s^2)$. The upper endpoint follows from the paid observation table. An implementation of halving by explicit enumeration takes exponential work. Its time consumption alone gives no lower bound on other implementations.

**Barrier.** If $\mathrm P=\mathrm{NP}$, there is a deterministic polynomial-work learner using zero membership purchases and $O(ds\log s)$ worst-case failures on every stream. Consequently any unconditional super-$s\log s$ excess lower bound at fixed alphabet for **all** polynomial-work learners in this unit-price game would imply $\mathrm P\ne\mathrm{NP}$.

Here polynomial work means polynomial in the actual state bound, alphabet size and processed input length, including request boundaries. The state bound is used only to state the guarantee. This assertion concerns the charge $Q+M$ under a time restriction. Charging a positive price for every local step instead is a different objective, since merely reading the input can dominate it.

### Proof by coarse counting

At a given cap, encode labeled tables by canonical bit strings of the same length $N\ge1$. Exclude invalid encodings. Membership in the set $S$ consistent with the checked history of this phase and a proposed next output is polynomial-time decidable. We need only a constant-factor estimate of its size. The following proof gives the relevant special case of [approximate counting in the polynomial hierarchy](https://doi.org/10.1137/0214060).

Test emptiness separately. For nonempty $S$, put $U=S^N\subseteq\{0,1\}^{N^2}$ and $t=N^2+1$. Find the least $\ell$ such that there are $t$ binary linear maps to $\ell$ bits with the following property. Each $x\in U$ is isolated from **every** other member of $U$ by at least one of the maps. This predicate has a fixed number of alternating polynomial-size quantifiers over the maps, $x$, the choice of map and the other member. Its matrix is decidable in polynomial time. Under $\mathrm P=\mathrm{NP}$ each fixed level collapses to polynomial time by eliminating the innermost block repeatedly and using closure under complement. The identity map gives an upper limit of $N^2$ on the search.

Counting isolated cells gives $|U|\le t2^\ell$. Conversely, with $2^\ell\ge2|U|$, a uniformly random binary matrix fails to isolate a fixed $x$ with probability at most $1/2$ by a union bound. The $t$ independent matrices therefore miss some point with probability at most $2^{N^2-t}<1$. Minimality gives $2^\ell\le4|U|$. Since $t\le4^N$, the score $2^{\ell/N}$ lies between $|S|/4$ and $4|S|$. Only the integer $\ell$ needs to be compared.

Predict the larger estimated class. It has at least $1/17$ of the current candidates. A mistake removes at least that fraction or empties the phase. Successful checks can only reduce the surviving count. The same doubling sum as before gives $O(ds\log s)$ failures. Only the checked history is stored. Each attempted cap is below $2s$ on a realizable stream. If a time bound polynomial in the observed prefix alone is desired, pause when the next cap exceeds the round number. Predict a constant until that cap is affordable, then resume on subsequent requests. There are fewer than $2s$ such waiting rounds in total.

### What the older bounds count

| Result | Resource and consequence here |
|---|---|
| [Balcázar et al.](https://www.cs.upc.edu/~gavalda/papers/ngc.pdf) and [Kruger, Garhewal & Vaandrager, Theorem 1](https://proceedings.mlr.press/v217/kruger23a/kruger23a.pdf) | The latter gives a weighted lower bound for exact active identification. The coefficient of a failed equivalence query is $\lceil s/2\rceil-1$. For a fixed alphabet, linearly many such answers can already pay a quadratic right side. The counts are separate worst cases. |
| [Angluin, 1990](https://doi.org/10.1023/A:1022692615781) | Exact identification by equivalence queries with constrained representations. An arbitrary online predictor may be improper, and its local verifier cannot issue a global equivalence certificate. |
| [Kearns & Valiant](https://www.cis.upenn.edu/~mkearns/papers/cryptojacm.pdf) | Conditional hardness of efficient distribution-free learning from examples. A no-probe polynomial mistake bound would yield a predictor by sampling a random online prefix and averaging its next error. That argument supplies no quadratic lower bound when adaptive membership purchases are permitted. |
| [Zhang & Chaudhuri](https://proceedings.mlr.press/v49/zhang16a.html) and [Neu & Zhivotovskiy](https://proceedings.mlr.press/v125/neu20a.html) | Online learning with abstention treats the current example. The decoder converse here additionally permits the purchase of arbitrary other words. |

### Reproduction

Run `python3 experiments/dfa_prices.py`. It independently constructs transition tables for the packed automata, checks the routing of 154,952 words, and compares an exhaustive decision recursion with the exact digit formula on 2,112 parameter combinations. The recursion permits testing any live value before predicting. The guarded vote is also checked at seven prices on all 64 two-state binary transition and output tables.
