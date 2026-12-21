# Learning a word rule without being told its size

[Experiment and original promise gap](MPI-Shared-Words.md) · [Executable checks](../experiments/verified_dfa.py) · [Query model](MPI-Grammar.tex) · [Lean verification](#lean-verification) · [Failure prices and computational limits](MPI-DFA-Prices.md)

## What one bit buys

An input is a word over $d\ge2$ letters. A fixed unknown function returns one bit. Each request permits one prediction with a compulsory check of price $v$. The check reports whether the prediction is correct **on this word**. A rejection costs one extra unit and returns the correct answer. The learner can also buy individual word values at unit price, including during preparation. It gets no other information about the function. Local computation and memory are free. Define $A$ as the number of these purchases plus the number of rejected first predictions. Total cost is $mv+A$ before any delivery fee.

Equivalently in the binary case, a failed check reveals the bit and the extra unit can pay for a compulsory corrected submission. If a program can flip a wrong bit and deliver it for free, the label-only lower bound disappears. The theorem requires a positive price for a failure or a new attempt. Neither a free stream of guesses nor an oracle that searches for a global counterexample is part of this contract.

**Finite theorem.** There is a single exact online policy, given neither a rule nor a state bound, such that for every binary deterministic finite automaton with at most $s$ states, $s\ge5$, and every stream of $m$ requests,

$$
A\le \min\left\{m,\ \sum_{r=1,2,4,\ldots,2^{\lceil\log_2 s\rceil}}
\big(1+r+dr\log_2 r\big)\right\}.
$$

Conversely for every randomized exact learner, even if told $s$, some such target and fixed stream satisfy

$$
\mathbb E A\ge \tfrac12\min\{m,dnk\},\qquad
k=\left\lfloor\log_2((s+1)/3)\right\rfloor,\quad n=2^k .
$$

Thus the worst-case excess has order **$\Theta(\min\{m,ds\log s\})$**. Here $s$ can be the minimal state count of the actual target for the upper bound. The converse is minimax within a size class. No pointwise lower bound of this magnitude holds for every individual function.

### Upper bound by doubling and halving

Start with all labeled machines on one state. At capacity $r$, list the $N_r=2^r r^{dr}$ transition and output tables with fixed initial state 0. Vote by majority on each request. Keep precisely the tables consistent with the checked answer. Every error removes at least half. If the list empties, start afresh at $2r$ on the next request. A phase costs at most $1+\log_2 N_r$ mistakes including the last possible emptying. Once $r\ge s$, padding by unreachable states includes the target. The geometric sum gives the bound. Every finite prefix is answered exactly even if the target is outside all finite classes. There are no membership purchases on this path.

The method uses exponential local work. For any fixed finite output alphabet of size $q$, plurality still removes at least half on a mistake when fallback supplies the correct output. Replace $r$ by $r\log_2 q$ in the output-table term. This includes the group-valued example, with a state for each reachable product, without revealing the multiplication rule.

### Lower bound with arbitrary paid probes

Use a complete binary selector tree of depth $k$ with $2n-1$ states and a shared bank of $n$ decoder states numbered $0,\ldots,n-1$. The tree outputs zero. Selector letters 0 and 1 navigate it. Any other letter strictly before the leaf enters decoder 0. From each leaf $i$, each of the $d$ letters $a$ goes to an arbitrary decoder $j_{ia}$. Decoder $j$ outputs its low bit. Letter 0 shifts the index right once, and every other letter sends it to 0. There are $3n-1\le s$ states.

For $0\le \ell<k$, the word

$$
\operatorname{bin}_k(i)\ a\ 0^\ell
$$

reads bit $\ell$ of $j_{ia}$. These $dnk$ words have independent fair answers under uniformly chosen entries. **Every possible probe** reads one of these individual bits or a fixed zero. There are no side queries exposing combinations of bits.

Request the first $\min(m,dnk)$ distinct witnesses in a fixed order and pad with repeats if necessary. For each such bit, charge its first preemptive purchase if one occurred. Otherwise flip just that bit while fixing the other bits and the learner's random tape. All observations up to its first prediction agree, so one of the two predictions fails. No fee is charged to two bits. Averaging yields the lower bound and selects a fixed table before the random tape is drawn.

**Independent words.** For i.i.d. requests with masses $p_w$, the same coupling gives a lower bound of $\tfrac12\sum_{w\ \mathrm{witness}}[1-(1-p_w)^m]$ on the worst target's expected cost. In the stop grammar with stop probability $\rho$ and least unconditional letter probability $p_{\min}>0$, every witness has length at most $2k$. This gives at least $(dnk/2)(1-e^{-m\rho p_{\min}^{2k}})$. The saturation horizon is polynomial in $s$ for fixed grammar. The arbitrary-stream bound does not assert the same short-horizon rate for every source.

### A polynomial-work policy

A membership oracle is optional for the upper bound above. When individual labels can be purchased, there is also a computationally efficient learner. Let $L$ be the maximum request length, taken at least 1.

1. Start with access words $P=\{\epsilon\}$ and suffixes $E=\{\epsilon\}$. A row is $(f(ue))_{e\in E}$. Cache all queried labels. Close the table by adding a successor $ua$ whenever its row differs from all rows in $P$. Each represented row has one representative. Transition to the representative with the successor's row. Read the output at the empty suffix.
2. Run this hypothesis on the next word $w$. Acceptance verifies exactly that word. On rejection deliver the fallback value. Let $p_i$ be the representative reached after the first $i$ letters. Set $z_i=f(p_i w[i:])$. The endpoints are the true label and the rejected prediction. Bisect while keeping different endpoint values. Monotonicity is unnecessary.
3. At adjacent differing endpoints $i,i+1$, the suffix $w[i+1:]$ separates the previously merged words $p_iw_i$ and $p_{i+1}$. Append the suffix and close again. Existing rows remain different. The successor now differs from every old row, so the state count increases.

Different rows imply different target residuals. The sizes of $P,E$ are each at most $s$. This proves at most $s-1$ failures and at most

$$
(d+1)s^2+(s-1)\lceil\log_2 L\rceil
$$

membership purchases. The first term counts the final cached rectangle $(P\cup P\Sigma)E$. Endpoints in the bisection are already known. Access words have length at most $s-1$ and suffixes at most $L$, so table work and query lengths are polynomial. The two policies trade local computation against paid information. The tight acquisition result alone gives no tight FLOP rate.

## Lean verification

The formal game takes a list of requests. Its inductive play trees may buy any word or predict the next requested bit. Both continuations branch on the resulting label. The failure fee includes delivery of the correct label. The policy tree for the upper bound is built by a causal recurrence, using the target only to evaluate branches. The lower bound quantifies over **all** such trees, including those designed with advance knowledge of the whole stream.

| Lean source | Main property |
|---|---|
| [DFAVote](../proofs/MPI/DFAVote.lean) | Complete enumeration, exact table count, unreachable-state padding and halving after a mistake |
| [DFAHalving](../proofs/MPI/DFAHalving.lean) | Strict power-of-two size invariant and total phase sum even across restarts |
| [DFADecoder](../proofs/MPI/DFADecoder.lean) | Actual machine on $3\cdot2^k-1$ states, all word evaluations factored through an assignment-independent address, witnesses of length at most $2k$ |
| [DFAGame](../proofs/MPI/DFAGame.lean) | A per-address bill on paired assignments and no double charging |
| [DFALower](../proofs/MPI/DFALower.lean) | Flip-invariant finite average, a common target for any finite lottery of learner strategies, arbitrary prices and horizon |
| [DFAContract](../proofs/MPI/DFAContract.lean) | Same cost function for both directions and explicit bounds at every $s\ge5$ |
| [DFAPrice](../proofs/MPI/DFAPrice.lean) | Single-digit lower bound and attaining strategy for distinct equality tests in the [price theorem](MPI-DFA-Prices.md) |

The entry points `MPI.DFA.upper` and `MPI.DFA.lower` give the following integer bounds with $\ell=\lfloor\log_2 s\rfloor$,

$
\frac{\min(m,ds\ell)}{48}
\le \inf_{\pi}\sup_{f,S}\mathbb E A_\pi(f,S)
\le \min\{m,4s(2+d(\ell+1))\}.
$

The sharper phase sum and decoder constants appear in `halving_bound` and `Decoder.decoder_bound`. The lower-bound order of quantifiers is a single public stream, then a lottery of strategies, then a single machine, then the average over the lottery. Repetitions encode rational probabilities. The proof of `Decoder.distribution` is stronger than a separate worst machine for each deterministic tape. The same uniform distribution of hidden tables works for every tape.

**Extension beyond the formal finite game.** For an arbitrary randomized learner with almost-sure termination, discard a common null set over the finitely many hidden tables at this horizon. Each fixed surviving tape visits finitely many nodes on their union of paths. Fill unreachable branches by arbitrary predictions to obtain a finite tree with the same bills on this support. Average the distributional bound over the coins and maximize over the finite table set. This integration step, the i.i.d. extension, the multivalued generalization and the polynomial-work observation table remain hand arguments.

## Interpretation and checks

Without a verifier, exactness over unbounded finite machines forces one value query per distinct word, even for a constant target, by the single-word modification argument. With verification, on that same target the one-state phase makes at most one mistake. At fixed $s,d$ the excess over mandatory checks is bounded, even on a grammar with $\Theta(m^\alpha)$ distinct words. The information contracts differ. At positive $v$ **total checking work still grows linearly**. There is no finite-time certificate of equivalence on all words. A new stream can still expose a previously invisible discrepancy.

The proof adapts standard [halving](https://www.cs.ox.ac.uk/people/varun.kanade/teaching/CLT-HT2018/lectures/mistakebound-online.pdf), [Angluin's observation tables](https://www.sciencedirect.com/science/article/pii/0890540187900526) and [counterexample localization](https://proceedings.mlr.press/v34/isberner14a.html). The $s\log s$ shattering order at fixed alphabet is classical, see [Ishigami and Tani](https://www.sciencedirect.com/science/article/pii/S0166218X9600025X). The explicit decoder here also controls off-stream membership probes. The role of the verifier is to supply counterexamples only when an actual prediction fails.

Run `python3 experiments/verified_dfa.py`. The test enumerates all 64 two-state binary tables, all 16 and 65,536 wiring choices at $(d,k)=(2,1),(2,2)$, larger selector samples and 100 random five-output machines. It checks exact delivery, the purchase and failure bounds, and the whole independent-bit readout. The implementation checks and the Lean proof are independent.
