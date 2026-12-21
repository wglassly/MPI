# KRL completeness for finite controllers

**Haodi Li & GPT** · Research supplement to [§§4, 6 and 14](mpi.pdf)

The [unified additive theorem](MPI-KRL-Unified.md) proves the behavioral criterion, mask-preserving compilation and simultaneous necessity in one model. The Boolean result below is recovered by erasing producer numbers at the NAND interpretation.

A controller can prepare state before demand (K), share the result of a gate within a round (R), and commit updates for future rounds (L). This note proves two statements with different quantifiers.

1. **Behavior.** A deterministic response law on all finite histories admits a single finite KRL controller exactly when it has finitely many distinct future response laws and a uniformly finite set of relevant input coordinates.
2. **Cost.** For every mutable program there is a KRL controller with the same answers, boundary states, ordered work events and ordered writes in every scenario. The converse holds as well. Consequently the two models have the same feasible costs and infima for every common evaluation based on those observations.

The first statement starts with no machine at all. The second starts with an independently defined machine in which a program can overwrite its own storage and immediately branch on the result. An implementation obtained from the first statement can be very expensive. The proof of the second never enumerates response laws.

## 1. Protocol and implementation

A bank is a sequence of bits indexed by natural numbers. A pilot bank arrives once. Then each request presents a bank and requires one bit. The initial persistent bank is zero. A program is chosen before the pilot and consists of one preparation block and one service block used repeatedly. Scratch space starts at zero in each block. The preparation result bit is private. The environment can choose the next request from previous public answers. It cannot interrupt a block. A scenario fixes the pilot, this response rule and a finite horizon. The horizon can vary without recompilation.

A KRL block is a finite branching network. A NAND gate assigns a fresh wire. A test chooses a continuation. Both may read input coordinates, the entry snapshot of persistent state and current wire values. Unassigned wires read as zero. Each executed gate result remains available for reuse until reset. A leaf selects an answer wire and routes wires to a finite ordered list of fixed addresses. The final write to each address wins. There is no computation at the leaf. Only the committed bank survives. The preparation leaf establishes K. Service leaves implement L. R is the ability to feed one wire to multiple slots.

All block addresses are static. Code, wiring and wire references are free in the event count. Each gate, test and write has a record, including overwritten writes. Preparation and service can have different prices. The results below concern this interface.

## 2. Characterization from answers alone

Let $X=\{0,1\}^{\mathbb N}$. Write $F(p,h,x)$ for the answer to request $x$ after pilot $p$ and finite request history $h$. In this note histories are written chronologically. Lean stores the newest entry first. For any prefix define its **residual**

$$
D_{p,h}(u,x)=F(p,hu,x).
$$

Two histories, possibly with different pilots, have the same residual exactly when every finite continuation gives the same next answer. Taking all prefixes of a continuation then gives equality of the entire future answer stream.

**Theorem 1 (external behavior).** One KRL controller realizes $F$ simultaneously on all pilots and all finite request streams if and only if both conditions hold.

* The set of functions $D_{p,h}$ is finite.
* Some finite index set $S$ works at all times. Pilots agreeing on $S$ induce the same initial residual. For every $p,h$, requests $x,y$ agreeing on $S$ give equal immediate answers and equal successor residuals $D_{p,hx}=D_{p,hy}$.

Neither condition mentions a program, a stored representation or an optimum. With a fixed finite input width the second is automatic. The first is the finite-index condition of the classical Myhill–Nerode construction, applied to responses. The additional issue for this interface is a uniform footprint on an infinite bank.

**Proof.** Collect all external addresses and write destinations in the service network. If two incoming states agree on that list, identical requests give identical answers and preserve agreement. Induct on future requests. Thus a list of length $k$ gives a cover by at most $2^k$ residuals, with possible duplicates. Adding the preparation footprint gives a valid $S$ for pilot and request observations.

Conversely, list the finitely many residuals. A state can encode a residual by one bit per list entry indicating equality. Preparation encodes $D_{p,\varnothing}$. Given residual $r$ and request $x$, return $r(\varnothing,x)$ and encode the function $(u,y)\mapsto r(xu,y)$. This update depends only on $r$ and $x$. It does not require the hidden history. Replacing the pilot or request by its restriction to $S$ with zeros elsewhere preserves both the answer and the residual. The finite table construction below implements both transitions. Induction on the history proves that the code represents the correct residual at every reachable state. Unreachable codes can be completed arbitrarily. This is an existence proof using classical choice. The synthesized finite network performs no function equality test at runtime.

For adaptive requests, matching all earlier answers makes the next input the same. Induction gives the entire delivered stream for one controller simultaneously over all scenarios. ∎

[Lean](../proofs/MPI/KRLHistory.lean) · `History.history_iff` · `History.capacity` · `History.adaptive`

**Independence of the conditions.** Consider the law that answers one when some coordinate of the current request is one. It has a single residual. Flipping one bit outside any proposed footprint changes the answer on an otherwise blank request. Conversely, answer one when the past requests have contained equally many zeros and ones in coordinate zero. One coordinate suffices. Prefixes of $n$ ones induce pairwise different residuals, as a continuation of $n$ zeros followed by a query distinguishes length $n$ from every other such length. These examples are mathematical illustrations.

### Finite table construction

**Lemma 2 (one block).** A map $T(x,s)=(b,s')$ is realizable by a finite network exactly when some finite list $J$ has the following two properties. Outside $J$, $s'=s$. On $J$, the new state and the answer depend only on the restrictions of $x,s$ to $J$. The same characterization holds for the mutable programs below.

Necessity follows by structural induction, taking the union of both branch footprints. For sufficiency, inspect both input and old state at every listed index and precompute each leaf on the pair of masked banks. Wire zero supplies false. One NAND supplies true. The leaf routes these two constants to the answer and all listed destinations. For a list of length $k$ this particular construction has exactly $4^k$ leaves, $2k+1$ work events and $k$ writes on every path. These are construction counts, with no optimality claim. The mutable version follows by the two translations in Theorem 3.

[Lean](../proofs/MPI/KRLLocality.lean) · `finite_support_iff` · `mutable_iff` · `table_correct` · `table_size`

## 3. Preservation of feasible costs

A source block is a finite imperative program. It can compute NAND into any temporary register, test a pin, store a temporary into a persistent cell or return a temporary. Its tests and NAND operands can read inputs, registers and the **current** persistent state. Stores execute immediately. For example, a program can write a one, erase the source register, branch on the updated cell and write a zero to the same cell. The branch must see one and the next request must see zero.

For a block record the answer, final state, ordered list of gate operand pairs and test outcomes, and ordered list of address–value writes. The work list is chronological. Lean represents writes newest first. These projections omit the physical interleaving of work and writes. For a program $a$ let $B_a$ be the function taking every scenario to the sequence of these records, starting with preparation. An evaluator sees the record. Future rounds see only the committed state and their own requests.

**Theorem 3 (uniform, cost-preserving normal form).** There are fixed translations $C$ to networks and $D$ to mutable programs such that

$$
\forall a\; B_{C(a)}=B_a,\qquad
\forall q\; B_{D(q)}=B_q .
$$

The translators take no scenario, task specification or price argument.

**Proof.** Keep a map from mutable temporary names to immutable wire names and a list of pending writes from addresses to wire names. The invariant at a source instruction is as follows.

* The source temporary bank is the wire bank read through the map.
* Applying pending writes to the entry snapshot gives the source persistent bank.
* Every referenced wire precedes the next fresh name. Allocating that name leaves the map's old values and the pending write values unchanged.

A store appends a route referring to the wire at that moment. A persistent read uses the newest pending route for that address, falling back to the snapshot. A NAND allocates a fresh wire and changes one name. Earlier routes still refer to the original wire. A test therefore sees the same bit. Both continuations are compiled with the same incoming invariant. At return, the leaf emits the accumulated writes, including duplicates. Induction on the source program gives equality of all four recorded fields for every input and incoming state.

In reverse, issue one assignment at each new wire and emit all stores at the leaf from oldest to newest. At each earlier test the entry snapshot remains available. This implements the network semantics exactly. Applying the same translation to preparation and service gives equality of the two step functions. Substitution into the episode recursion yields the claim, including adaptive feedback. ∎

[Block proofs](../proofs/MPI/KRLCompiler.lean) · `emit_correct` · `compile_correct` · `reverse_correct`
[Episode proofs](../proofs/MPI/KRLCompleteness.lean) · `compile_all` · `reverse_all` · `completeness`

**Corollary 4 (evaluation).** For any admissibility predicate $A$ on whole behaviors and any common functional $J$, including vector costs,

$$
\{J(B_a): A(B_a),\ a\text{ mutable}\}
=
\{J(B_q): A(B_q),\ q\text{ KRL}\}.
$$

Indeed either witness can be translated before any world is drawn. Taking greatest lower bounds gives $J^*_{\rm mutable}=J^*_{\rm KRL}$ whenever defined, without assuming attainment. For example, one may aggregate a fixed pathwise tariff by expectation or worst case when defined. A translated program keeps both its bill and the benchmark. Therefore $I$ and $I_E$ agree on their respective positive domains with a common compulsory floor. The Lean statements establish the feasible sets, greatest lower bound equivalence and unit simulation factors. The score equalities follow by substitution.

[Lean](../proofs/MPI/KRLCompleteness.lean) · `spectrum` · `optimum` · `unit_transfer`

## 4. Two boundaries

**Behavior.** A transition that complements the entire persistent bank fails Lemma 2. Outside any finite footprint there is still a bit to change. This concerns a specified internal transition. Identical public answers can of course admit different internal representations.

**Physical time.** Start one block with cell zero set, blank input and zero scratch. Require the program to clear that cell and return one. Charge one per work event and store, plus $p\in\mathbb N$ if the first store occurs after any work. Both machines need a store to clear the cell and work to produce one. A mutable program stores zero first and computes one by NAND. A network must compute before its leaf. One gate and one write suffice. Hence the exact optima are

$$
J^*_{\rm mutable}=2,\qquad J^*_{\rm KRL}=2+p.
$$

The witnesses have identical recorded projections. This tariff reads an additional fact about physical time. The ratio is unbounded as $p$ grows. A code-size charge, a limit on the number of live wires or observations during a block would also require separate analysis.

[Lean](../proofs/MPI/KRLBoundary.lean) · `infinite_writes` · `Order.same_projections` · `Order.order_gap`

## 5. Interpretation and verification

The behavioral characterization concerns deterministic controllers, one-bit deliveries and arbitrary finite horizons. The cost comparison uses all three permissions and the specified event interface. It gives no translation for an arbitrary primitive set, no bound on synthesis cost and no claim that every task needs all three permissions. The [simultaneous deletion theorem](MPI-Necessity.md) concerns a separate task family. It requires its own argument for any transfer of the three restricted optima.

[Executable checks](../scripts/KRLExamples.lean) enumerate all 256 deterministic transitions with one input bit, one writable state bit and one answer bit. A separate case checks a branch following a destructive register update and two writes to the same address.

The Lean namespace is `MPI.KRLCompiler`. Run the following from the repository root.

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true scripts/KRLExamples.lean
```
