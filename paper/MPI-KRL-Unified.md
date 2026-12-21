# KRL completeness and necessity in one additive machine

**Haodi Li & GPT** · Research supplement to §§4, 6 and 14

[Main theorem](../proofs/MPI/KRLUnified.lean) · [Behavioral characterization](../proofs/MPI/KRLForms.lean) · [Cost and behavior](../proofs/MPI/KRLInterface.lean) · [Executable checks](../scripts/KRLExamples.lean)

## 1. Main result

Fix a machine with natural-number registers, zero, binary addition and tests for nonzero. One controller is chosen before the pilot. Each addition, test, persistent write and public delivery costs one. There are no numeric literals other than zero. Register addresses and control flow cannot be cast to data.

Let $S$ be any subset of the three permissions K (preparation writes), R (within-block sharing) and L (service writes). Let $J_S(n)$ denote the smallest uniform budget for the following task. Set $M=2^{n^2}$. For arbitrary positive integers $u,v$, the pilot supplies $Mu$. Each of $n$ requests then supplies $u,v$ and requires the numerical answer

$$
y=Mu+2^n v .
$$

The pilot never supplies $v$. The service input never supplies $Mu$ directly. The task accepts **any** route to the correct integer on every request. It specifies no intermediate sums, proof shape, cache contents, wire identities or permission checks.

**Theorem 1.** In this model the following three conclusions hold.

1. For every permission set, mutable register programs and networks with boundary commits realize the same block behaviors, including charged events. Their feasible budgets and optima agree.
2. With full permissions, a response law on arbitrary finite histories is realizable exactly when it admits the finite family of piecewise linear history features in §3.
3. For every integer $f\ge 1$, take $n=12(f+1)$ and $j=J_{\{K,R,L\}}(n)$. Both implementations satisfy

$$
0<j\le 4n+3,\qquad
\boxed{\quad J_S(n)\le f j\quad\Longleftrightarrow\quad S=\{K,R,L\}.\quad}
$$

The same $n$, input protocol and tariff serve **all seven** proper subsets. Every minimum exists and is finite. The equivalence concerns the best feasible budget of a class. A program with all permissions can still waste work.

The Lean namespace is `MPI.KRLCompiler.Machine`. The main entries are `complete`, `history_iff`, `mutable_history`, `unified` and `budget_iff`. The last statement uses explicit feasibility at budget $fj$. The proof of the gap does not require an exact closed form for $j$.

## 2. Operational definitions and exact translation

A block sees a fixed input bank, an incoming persistent bank and zero scratch. Banks have natural-number addresses. Programs are finite and use static addresses. Preparation starts with zero persistent state. Its answer stays private. The same service block runs on every request, with scratch reset. The only state passed between blocks is the resulting persistent bank.

* A mutable program can overwrite scratch and immediately store a scratch value into persistent memory. Subsequent instructions can read and branch on the new value.
* A network appends fresh gate outputs. It reads an immutable entry snapshot. Only the terminating leaf routes wires to the answer and an ordered list of writes.

In both languages a returned value or store must come from scratch. Blank scratch reads zero. A test can branch on an input, a cell or a scratch value. It produces no numerical data. The existing `Code` and `Net` syntax, including the historical name `Code.nand` for the binary instruction, is reused. The interpretation supplies the operation.

**Permissions.** K off forbids writes in preparation. L off forbids writes in service. In either case tests and computation are still permitted and charged. For R, number the executed gates in each block starting at one. Every operand slot, test, answer and write referencing a gate result counts as a use of its number. With R off the list of positive numbers so used must have no repetition. An input, a blank or a value retained from an earlier block has number zero and is freely readable. Identical numerical values produced by different gates have distinct numbers. Programs cannot inspect the numbers.

Critically, an immediate store keeps the producer number on a subsequent read within the block. A write followed by a read cannot turn a fresh result into a reusable input. At a block boundary all numbers are erased. Legality is checked on every input and incoming state, independently of what a particular task happens to reach.

**Proof of part 1.** Translate a mutable temporary by its current wire name. Translate a cell read by the most recent pending route to that cell, or by the entry snapshot if there is none. A store saves the wire name at the instant of the store. Every future gate has a fresh number, so subsequent overwrites cannot change a saved value or its producer. The induction invariant identifies the mutable state with the snapshot after applying pending routes and the temporary bank with the renamed wire bank. It also retains every overwritten store. The reverse translation assigns consecutive scratch addresses and performs stores from oldest to newest at the leaf.

The translations preserve the answer, final state, ordered work list and ordered write list with all producer numbers. Hence they preserve every permission check, on both branches of every test, with one translation for all task inputs. Applying the translations to both blocks proves equality of feasible specifications for each mask. In particular no optimality assumption enters the translations. ∎

[Machine proof](../proofs/MPI/KRLMachine.lean) · `emit_correct`, `forward`, `backward`, `complete`

At Boolean NAND and the identity test, erasing the instrumentation recovers the original [Boolean semantics](MPI-KRL-Completeness.md) for both programs and networks. This is verified by `original_program` and `original_network`. The cost comparison omits the physical interleaving of work with stores, as in the earlier supplement.

## 3. Behavior without a prescribed implementation

Write $F(p,h,x)$ for the answer after pilot $p$, finite request history $h$ and current request $x$. Here $hx$ means appending $x$. Lean stores the newest item first.

A map $(x,s)\mapsto (y,s')$ has **piecewise linear form** if there is a finite set $D$ such that outside $D$ the state is unchanged. On each pattern of zeros and nonzeros of $x,s$ on $D$, the answer and the new coordinates in $D$ are homogeneous linear forms in finitely many input and old state coordinates, with nonnegative integer coefficients. The forms may mention other coordinates. There are only finitely many rows and patterns, so the union of their supports is finite.

**History criterion.** There are finitely many natural-valued features $z_i(p,h)$ of a history and two maps $I,P$ of the above form satisfying

$$
z(p,\varnothing)=I(p,0)_{\rm state},\qquad
\big(F(p,h,x),z(p,hx)\big)=P\big(x,z(p,h)\big).
$$

The feature equations refer to numerical functions of histories. They contain no instruction set, prices, resource flags, or quantification over optimal programs. In Lean, $z$ is stored as a bank. `finite_features` proves it is zero outside the union of the two finite update sets for every history.

**Proof of part 2.** Evaluate a network symbolically with a distinct basis vector for each input and state coordinate. Addition concatenates lists of basis vectors, which sums the corresponding rows. A sum of naturals is nonzero exactly when some summand is nonzero. Thus fixing the initial zero pattern on the footprint determines every branch. Each leaf returns a row and routes rows to the changed coordinates. Untouched coordinates retain their original values.

Conversely, a finite tree of tests selects the zero pattern. On each leaf, accumulate each row using repeated addition, starting from zero. Earlier completed rows keep their wire names while later rows are computed. Commit the selected outputs once. These two constructions prove the one-block characterization. Inducting on the history proves the feature criterion for both languages. Tabulation can require large code and many additions. Part 1 uses direct compilation instead. ∎

The criterion allows unbounded numerical memory in finitely many coordinates. For example a running sum can induce infinitely many future responses. The finite-residual criterion of the Boolean supplement therefore needs a different statement here.

**Connection to the tariff.** `fits_iff` proves that the recursive budget test coincides with external correctness on every required prefix together with a uniform bound on the sum of actual preparation and service charges. This identifies the law in the feature equations with the answers used to score the controller.

## 4. One numerical witness for all deletions

For $n\ge4$ the following bounds hold simultaneously. The last three rows permit any further deletion.

| Rights | Bound on the optimal total budget | At $n=16$ |
| --- | ---: | ---: |
| K, R, L | $\le 4n+3$ | $\le 67$ |
| K missing | $\ge n^2$ | $\ge 256$ |
| R missing | $\ge 2^{n-1}$ | $\ge 32,768$ |
| L missing | $\ge n(n+1)$ | $\ge 272$ |

**Full upper bound.** Copy the pilot by adding zero and store it in cell zero. Test cell one at each request. At the first request, double $v$ exactly $n$ times, add the retained value and install the answer in cell one. This answer is positive. Later requests copy it by adding zero. Preparation costs two, the first delivery costs $n+4$ and each later delivery costs three. The sum is $4n+3$.

**Feasibility after every deletion.** A single fallback works with no permissions. Accumulate $M$ copies of input $u$ and $2^n$ copies of input $v$. Each partial sum feeds only the next addition or the final answer. Perform no writes. The finite budget $n(M+2^n+1)$ proves nonemptiness. Well-ordering then gives an attained minimum under each mask. This deliberately large program is used only for existence.

**Common lower-bound instance.** Every successful program must handle $u=v=1$. Write $[a]_m$ for the least nonnegative residue modulo positive $m$, with $[a]_0=a$. A single addition satisfies

$$
[a+b]_m\le [a]_m+[b]_m.
$$

Starting with residues at most one, a block with $w$ work events can produce an answer of residue at most $2^w$. Tests contribute to $w$ and cannot increase this maximum. The bound holds on each executed branch.

**K missing.** No preparation result can reach the first request. For modulus zero the available magnitudes are at most one. Answering $M+2^n$ requires at least $n^2$ work events. The pilot provides a time-limited numerical shortcut. Reconstructing its value later is possible and costly.

**L missing.** Every pilot quantity and therefore every prepared cell is a multiple of $M$. Its residue modulo $M$ is zero, regardless of the preparation algorithm or storage size. Without service writes this remains true at every request. The required residue is exactly $2^n$ because $n<n^2$. Each delivery needs at least $n$ work events and one delivery charge.

**R missing.** The same residue now yields a stronger first-request bound. Let $t$ be the incoming scratch bank at a position in the executed block. For a suffix with $w$ work events, let $U$ be its list of positive producer numbers consumed, including the answer and all stores. On a legal path,

$$
[\mathrm{answer}]_M
\le 2w+\sum_{i\in U}[t_i]_M .
$$

Here $t_i=0$ for wires that have not yet been assigned. To see the inequality, induct backwards. At a leaf the answer wire is counted or is blank. At a test, adding its operand only increases the available bound. At a gate, the new producer can enter the suffix sum at most once, by the no-repetition check. Its residue is bounded by the two operand residues. Earlier wires are charged to the corresponding operand slots. Each raw operand contributes at most one. Thus the increment is at most two plus the credit for incoming wires. At entry scratch is blank, so $2^n\le 2w$. The argument allows arbitrary branch trees and does not prescribe a doubling algorithm.

By part 1 all three bounds apply equally to mutable programs. Since $n^2\le 2^n$ for $n\ge4$, every proper mask costs at least $n^2/2$. For $n=12(f+1)$ one has $2f(4n+3)<n^2$. This proves part 3. ∎

[Work inequalities](../proofs/MPI/KRLWork.lean) · [Programs and task](../proofs/MPI/KRLTask.lean) · [Simultaneous optimality comparison](../proofs/MPI/KRLUnified.lean)

## 5. Consequences and scope

Using the full class as the common benchmark, the best efficiency available to a restricted class is $J_{\{K,R,L\}}/J_S$. For every proper $S$ this is at most $2(4n+3)/n^2$, tending to zero. This consequence uses a fixed benchmark across interventions. If each class were evaluated against its own optimum, every optimal controller would score one.

The proof counts arithmetic events on unbounded natural words. The pilot value can already have $n^2+1$ bits. The protocol supplies it, charges for manipulating and storing it, and does not bill for its external production. Code size, bit movement and bit complexity are outside this count. Literal injection, shifts, arbitrary multiplication, or a price depending on operand width would change the proof obligations.

The earlier [tagged certificate experiment](MPI-Necessity.md) has a different task law and different numerical optima. Here necessity is proved anew in the same additive model used for completeness. Only elementary inequalities about $n^2$ and $2^n$ are reused from the earlier proof. No reduction from the old certificate oracle is assumed.

## Reproduction

Run `python3 scripts/check.py --extended` from the repository root. This builds the proofs, audits theorem dependencies, and executes [small checks](../scripts/KRLExamples.lean) including an immediate-store alias, a fallback with no repeated producers, and 54 combinations of horizon and input values for the full controller. The proofs quantify over arbitrary finite programs and all positive inputs.
