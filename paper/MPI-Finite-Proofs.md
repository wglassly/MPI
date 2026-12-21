# Finite converses in Lean 4.19

[Note 01](MPI-Grammar.tex) · [Note 02](MPI-Compute.tex) · [Pilot theorem and outstanding hypotheses](MPI-Pilot-Proof.md)

Run `python3 scripts/check.py --extended` from the root. The [audit](../scripts/Audit.lean) requires the entry points below and examines the axioms of all imported theorems.

## Conventions

Replicate each stream with its rational multiplicity in a list of length $H>0$. Clear the early price to $r/H$. Write $a_i$ for the **number** of streams activating key $i$ on this page. Values for a single stream can have arbitrary temporal dependence. Fix the random tape first. A common early policy precedes all these streams. The finite inequalities may be averaged over independent tapes. The measure-theoretic extension, the limit over countably many coordinates and the real-price approximation are separate hand arguments.

## Note 01 · coded replies

The entry point [MPI.Code.grammar_converse](../proofs/MPI/Residual.lean) takes an early reply tree over the $M=q^n$ assignments. Each leaf supplies an assignment trie and, for each stream, an online reply tree ending at leaves with identical requested **products**. The code may branch on arbitrary functions of the assignment, use variable lengths and use the complete future stream in its second phase. Every terminal fibre is a subset of its preparation fibre. For a stream $s$, let $\delta_s$ sum the excess fresh positions over one at each request. The conclusion is

$$
M\sum_i\min(r,a_i)\le r\sum_x B_x+\sum_s\sum_x Q_{sx}+M\sum_s\delta_s.
$$

Divide by $MH$ to get the average lower bound $F_\lambda-\Delta$. Maximizing over assignments only increases the bill. Request lists in the grammar have no duplicate index within a product. In the more general Lean statement the fresh count counts positions, which can weaken the bound for repeated positions.

1. [Residual](../proofs/MPI/Residual.lean) selects one pivot per request containing a fresh coefficient. It appends the other fresh values to each terminal transcript as actual $q$-ary queries in the augmented code. Left and right cancellation recover the pivot even for a noncommutative product. The new code determines all active coordinates. The actual policy never has to buy these extra values.
2. [QueryTree](../proofs/MPI/QueryTree.lean) groups assignments within each preparation leaf by successive coordinate values. At a trie branch of size $k$ with parent size $n'$ use $g_i(x)=Dn'/k$. At the preparation leaf $Y$ use $u(x)=DM/|Y|$. A common positive multiple $D$ of all integers through $M$ suffices. The formal input includes these local integer ratios and the partitions, with a singleton at the bottom of each trie. A finite code on the full table supplies them by grouping nonempty branches and padding unused slots. The parameter named `H` in the reply-tree types is a depth cap, independent of the count of streams.
3. [CodedConverse](../proofs/MPI/CodedConverse.lean) restricts each assignment trie to a terminal fibre. At a revealed coordinate at most one branch survives. At an omitted coordinate the child masses add. This bounds the leaf mass of $\prod_i g'_i(x)$ by $|Y|D^n$, with $g'_i=g_i$ on active coordinates and $D$ elsewhere.
4. [CodeMass](../proofs/MPI/CodeMass.lean) proves the weighted Kraft bound by induction on code forests. A separate integer arithmetic–geometric mean inequality passes from sums to products. Writing $P=D^M$ and $R_i=\prod_x g_i(x)$ gives $P\le R_i\le Pq^M$. The lower bound uses the child ratios, and the upper bound follows from the trie branching degree. The products telescope along each path. The proof compares $r$ copies of the early code with each coordinate's $a_i$ occurrences and cancels the integer scales. It never assumes a mutual-information or expected-length inequality.

The assumptions describe finite combinatorial witnesses. Constructing these trees and the common denominator from an external program, embedding the infinite grammar, and the hot-set interpolation algorithm of Note 01 are outside this theorem.

## Note 02 · scalar operations

[MPI.Cut.scalar_regret](../proofs/MPI/ScalarPath.lean) starts from an untagged path of binary scalar operations on functions over one common domain of assignments. It permits arbitrary reuse. The target scores are different, unavailable initially, and depend on exactly their specified blocks under single-coordinate variation. Each raw input depends on at most one coordinate. These are semantic conditions on inputs and targets. The path supplies neither gate charges nor a proposed cut.

[GateCut](../proofs/MPI/GateCut.lean) marks all computed scores, even unused ones. A coordinate is live if it has neither been charged nor appeared in any earlier marked target. Each available wire has at most one live coordinate. At an unmarked operation, charge the left operand's representative, using an arbitrary slack charge if it has no live coordinate. At a marked operation charge only the score and retire all its coordinates. Before the first mark involving block $i$, at most two of its coordinates can remain live. Consequently at least $(h_i-2)_+$ charges from that block are already present. Reusing an old wire cannot restore a retired coordinate. The disjoint log has exactly one entry per gate.

[FinitePrice](../proofs/MPI/FinitePrice.lean) gives the strengthened inequality. Let $k_i=1$ for scores and $(h_i-2)_+$ for blocks. The preparation determines counts $b_i$ **before** the future distribution is selected. For every finite list of distinct keys,

$$
\sum_i \left[
\min(r,a_i) k_i + (a_i-r)_+(k_i-b_i)_+ +(r-a_i)_+\min(b_i,k_i)
\right] \le rB+\sum_s Q_s.
$$

Discarding the last two nonnegative terms gives [MPI.Cut.finite_converse](../proofs/MPI/GateCut.lean). Retaining them gives the cost of missing hot gates and buying cold ones in Note 03. The same early counts work for both laws in a pilot test after fixing the pilot transcript and tape.

The real machine still needs one generic input shared across streams and coins. Its comparison outcomes select paths. Rational identities on these paths must hold on a common domain with enough independent variations to expose every required raw cell. This passage, reset-memory read costs, countable source bounds, and the construction of `WordCosts` and the complete-word simulator are outside these finite Lean results. The pilot proof remains conditional on those interfaces.
