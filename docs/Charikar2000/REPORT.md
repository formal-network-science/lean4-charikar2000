# Audit of the paper and the formalization

Paper: Moses Charikar, *Greedy Approximation Algorithms for Finding Dense Components in a Graph*, APPROX 2000,
Lecture Notes in Computer Science 1913, 84–95, <https://doi.org/10.1007/3-540-44436-X_10>. The audit was made against
the pages of the volume: the paper has no TeX source here. Page numbers are the volume's. Every claim has a label of
this formalization, after the paper's number (`lem:1`) or, for a claim without one, after its section (`sec3:dual`). The
label is in the docstring of the Lean statement and in [`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- Every mathematical claim that the paper makes itself is stated and proved: Lemmas 1 to 9, Theorems 1 to 4, Remarks 1
  and 2, the duals of Sections 3.1 and 5.1, the running times, and the claims of Section 6 on weights and on disjoint
  sets. The numbered results are stated as printed, with the conditions that the paper leaves implicit (Section 4).
- The running times are theorems about programs of a random-access machine with unit costs, which the formalization
  defines: a bound `O(f)` says that one program and one constant work for every input (Section 6).
- The one result that the running times take from the literature, a heap with the amortized bounds of Fibonacci heaps, is
  proved (Section 2).
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that
  every declaration of the library, and of the modules it uses from the libraries it requires beyond Mathlib, depends
  only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). Comparator accepts the Solution against the
  [Challenge](../../palomar/Charikar2000/Challenge.lean), with Lean's kernel and with NanoDa.
- The proofs follow the paper's arguments, except for the departures of Section 7: the polynomial time for the exact computation
  of `d(G)`, for which the paper gives no argument and the formalization has one of its own, and a repaired step in
  Lemmas 2 and 6 (E2).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | The duals (7)-(10) and (18)-(22) are misprinted, and the printed programs do not bound the densities (E3, E5) |
| Gaps | The complexity of computing `d(G)` exactly rests on the solution of linear programs in polynomial time, neither stated nor cited, for linear programs with irrational data (E1); "there were no such `r`" gives no strict inequality at the levels where `S(r)` is empty (E2) |
| Missing hypotheses | Nonempty sets in the densities; `n ≥ 2` and a bound on `ε` for the `O(log n / ε)` values of `c`; no loops for the density `d'(G)`; nonnegative weights (Section 4) |
| Redundant hypotheses | None in the statements of the paper |
| Use of cited results | Correct (Section 2). The factor 2 for `f(G)` was known, by another form of the greedy algorithm, from a paper that is not cited (Section 10) |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| A heap in which inserting an item and improving a key take constant amortized time, and deleting a best item logarithmic amortized time | the running times `O(m + n log n)`, pp. 89 and 94 | "Fibonacci heaps", without a reference: M. L. Fredman and R. E. Tarjan, J. ACM 34 (1987), 596–615, <https://doi.org/10.1145/28869.28874> | [`External.FredmanTarjan1984.heapQueue`](../../Charikar2000/External/FredmanTarjan1984/Heap.lean), from the theorems of lean4-nagamochi1992 | another data structure: the hollow heap of T. D. Hansen, H. Kaplan, R. E. Tarjan and U. Zwick, ACM Trans. Algorithms 13 (2017), 42, <https://doi.org/10.1145/3093240> |

The paper uses only the statement. The article of Fredman and Tarjan was not consulted: the use is standard.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The Cauchy–Schwarz inequality for integrals | Lemma 6, p. 90 | [`integral_sqrt_mul_le`](../../Charikar2000/Basic/MeasureTheory/Level.lean#L56), from Mathlib's Hölder inequality |
| Weak duality of linear programs | Section 5.1, p. 92; the first proof of Lemma 7, p. 93 | [`LinearProgram.value_le_dualValue`](../../Charikar2000/Basic/LinearAlgebra/LinearProgram.lean#L40) |
| The dual of a linear program | Sections 3.1 and 5.1 | [`LinearProgram.DualFeasible`](../../Charikar2000/Basic/LinearAlgebra/LinearProgram.lean#L32), for the canonical form `max cx`, `Ax ≤ b`, `x ≥ 0` |
| Linear programs are solved in polynomial time | the abstract, Section 1.1 and Remark 1 | not used: see E1 and Section 7 |
| `log(1 + ε) ≥ 2ε/3` for `0 ≤ ε ≤ 1`, or another such bound, behind the number of values of `c` | Remarks 1 and 2 | [`guesses_spec`](../../Charikar2000/Section4/Ratios.lean#L140) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Fibonacci heaps | pp. 89, 94 | correct: a run makes `O(n)` insertions and deletions, and lowers at most one key for each edge |

The other references give context: the flow algorithms for `f(G)` ([7], [13]), the density `d(S, T)` and its
`O(log n)`-approximation by the singular value decomposition ([3], [6], [9]), the densest subgraph on `k` vertices
([1], [2], [4], [5]), and the communities of the web ([8], [10], [11], [12]).

## 3. Errors and gaps in the paper

### E1. The complexity of computing `d(G)` (pp. 84, 86, 91)

"We also answer an open question about the complexity of the optimization problem for directed graphs." The answer is
Theorem 3: `d(G)` is the largest of the optimal values of `O(n²)` linear programs `LP(c)`. That this gives a polynomial
algorithm needs that linear programs are solved in polynomial time, which the paper neither states nor cites. The known
theorems are for rational data, and the bounds `√c` and `1/√c` of `LP(c)` are irrational unless `c` is the square of a
rational number. This is easily repaired: in the variables `x' = √c x`, `s' = s/√c`, `t' = √c t` the data are `0`, `1`
and `c`, and the value is multiplied by `√c`. To compare the values of two programs one compares their squares. The
claim holds. [`directedLPFeasible_iff_rational`](../../Charikar2000/Section4/LinearProgram.lean#L399) proves the change of variables, and
[`maxDirectedDensity_time_polynomial`](../../Charikar2000/RunningTimes.lean#L198) that a program finds sets of maximum density in polynomial time, by another
algorithm (Section 7).

### E2. "Suppose there were no such `r`" (pp. 87, 91)

Lemma 2 claims an `r` with `|E(r)|/|S(r)| ≥ v`, and argues: "Suppose there were no such `r`. Then
`∫ |E(r)| dr < v ∫ |S(r)| dr ≤ v`." For `r > max y_i` the set `S(r)` is empty, and the quotient is `0/0`. The integrands
are then equal, so that the strict inequality between the integrals needs a set of positive length of `r` with `S(r)`
not empty. If `y = 0`, there is none. Then `v = 0`, and any nonempty set will do. The proof of Lemma 6 has the same step.
Both lemmas hold. The formal proofs take the densest of the sets `S(r)`, with the density `v'`, and integrate
`|E(r)| ≤ v' |S(r)|`, which holds for every `r` ([`Weighted.lemma2`](../../Charikar2000/Section2/LinearProgram.lean#L135), [`Weighted.lemma6`](../../Charikar2000/Section4/LinearProgram.lean#L192)).

### E3. The dual (7)-(10) of the linear program for `f(G)` (p. 89)

(10) reads "`α_ij, γ ≥ 0`". The constraints `β_ij ≥ 0` are missing, and without them the program is not the dual. For the
complete graph on `0, 1, 2, 3` with a fifth vertex `4` joined to `3`, `f(G) = 3/2`. Write its edges as `(0, 1)`,
`(1, 2)`, `(2, 0)`, `(0, 3)`, `(1, 3)`, `(2, 3)`, `(4, 3)`. Then `α = 1`, `β = 0` on the first three, `α = 2/5`,
`β = 3/5` on the next three, `α = 7/5`, `β = -2/5` on the last, and `γ = 7/5` satisfy (8)-(10), and `7/5 < 3/2`. The
proofs do not depend on this, since the dual solutions that they use have values in `{0, 1}`. [`dual_feasible_iff`](../../Charikar2000/Section3/Dual.lean#L92)
proves that the program with `β ≥ 0` is the dual.

### E4. The proof of Theorem 1 (p. 87)

"The proof of Lemma 6 gives a construction of a set `S` that maximizes `f(S)` from the optimal LP solution." Lemma 2 is
meant.

### E5. The dual (18)-(22) of `LP(c)` (p. 92)

(21) reads "`∀j δ ≥ ∑_i α_ij`", where `β_ij` is meant, and (22) reads "`α_ij, γ, δ ≥ 0`", without `β_ij ≥ 0`. As printed,
`α = 0`, `β = 1`, `γ = δ = 0` is feasible with the value `0`, so that "any feasible solution to the dual is an upper
bound on the integral solution" fails for every graph with an edge. With (21) corrected, `β ≥ 0` is still needed. Take
the edges from `a` and `b` to `x` and `y`, one from `p` to `x` and one from `q` to `y`, and `c = 1`. Then `α = 3/4` on the
four edges, `α = 3/2` on the two others, `β = 1 - α`, `γ = 3/2` and `δ = 0` have the value `3/2`, and
`d({a, b}, {x, y}) = 2`. The next paragraph of the paper describes the right program: "`δ` is the maximum number of edges
`ij` assigned to a vertex `j`". [`directedDual_feasible_iff`](../../Charikar2000/Section5/Dual.lean#L90) proves that the corrected program is the dual.

### E6. Typos

- p. 90, proof of Lemma 6: "Also since `x_ij = min(s_i, t_j)`." is not a sentence. Its end is that of the same sentence
  in the proof of Lemma 2: `i ∈ S(r)`, `j ∈ T(r)` imply `ij ∈ E(r)`, for an edge `ij`.
- p. 90: "`Let c = |S|/|T|. then`".
- p. 85: "A related problem that was been extensively studied".
- pp. 90 and 92: (12), (13) and (19) are printed for "`∀ij`". They are for the edges `ij ∈ E`, as (2), (3) and (8).

## 4. Missing hypotheses

| Where | Missing hypothesis | Without it | In the formalization |
| --- | --- | --- | --- |
| Definitions 1 and 2, Lemmas 1 and 5 | `S` and `T` not empty | `0/0` | the density of the empty set, or of a pair with an empty set, is `0`; the lemmas hold for these too |
| The outputs of the greedy algorithms, pp. 88, 92 | the last set constructed is empty, and has no density | the algorithm compares `0/0` with the other densities | an output is not empty, unless the graph has no vertices ([`IsGreedyOutput`](../../Charikar2000/Defs.lean), [`IsDirectedGreedyOutput`](../../palomar/Charikar2000/Challenge.lean#L195)) |
| Theorem 1, second part; Theorems 3 and 4; the maximum average degree, p. 85 | a vertex | for a graph without vertices there is no `y_i`, no value of `c` and no average degree | `[Nonempty V]` |
| Lemma 8, Remarks 1 and 2, the running times for `d(G)` | `c > 0` | `1/√c` has no meaning; the ratios `\|S\|/\|T\|` are positive | `0 < c` |
| Remarks 1 and 2, and p. 94: `O(log n / ε)` values | `n ≥ 2`, and a bound on `ε` | for `n = 1`, or for a fixed `n` and a large `ε`, the bound is less than `1`, and one value is needed | [`guesses_spec`](../../Charikar2000/Section4/Ratios.lean#L140), [`greedy_two_add`](../../Charikar2000/Section5/Greedy.lean#L662) suppose `n ≥ 2` and `ε ≤ 1` |
| Section 6, `d'(G)` | no loops | a vertex with a loop has `d = 1` and `d' = 0`, so that no factor relates them | [`disjoint_approximation`](../../Charikar2000/Section6.lean#L199) approximates the density of the graph without its loops, which disjoint sets do not see |
| Section 6, weights | nonnegative weights | for the triangle with the weights `1, 1, -1` the linear program has a value of at least `2/3`, and `f(G) = 1/2` | [`Weighted.IsWeight`](../../Charikar2000/Weighted/Defs.lean#L26), [`Weighted.IsDirectedWeight`](../../Charikar2000/Weighted/Defs.lean#L71) |
| The running times | `n ≥ 2` | the bounds are `0` for some graphs with at most one vertex, and a program takes a step | `f + 1` stands for `f` |

## 5. Redundant hypotheses

None: the paper's statements have no hypothesis that the proofs do not use.

## 6. How the formalization reads the paper

- **Graphs.** An undirected graph is a `SimpleGraph` and a directed one a `Digraph` on a finite type. A directed graph
  may have loops, which the paper does not exclude, and `S` and `T` may meet, as the paper says. For the running times the
  vertices are `0, …, n - 1`.
- **The linear programs.** The variables `x_ij` are a function on all pairs, of which only the values at the edges count.
  [`LPFeasible`](../../palomar/Charikar2000/Challenge.lean#L82) and [`DirectedLPFeasible`](../../palomar/Charikar2000/Challenge.lean#L150) are the constraints as printed, for the edges `ij ∈ E`.
  An optimal solution is a feasible one whose value no other exceeds, and it exists.
- **The dual (7)-(10).** The two variables of an edge `ij` are `α i j` and `α j i`, the parts of the edge that its ends
  `i` and `j` get: (9) sums `α_ij` or `β_ji` over the edges at `i`, as the orientation of the edge requires.
- **"A set `S` maximizing `f(S)` can be computed from the optimal solution to the LP".** One of the sets `S(y_i)`, for `i ∈ V`, has the maximum density
  ([`theorem1_computed`](../../Charikar2000/Section2/LinearProgram.lean#L221)); for `d(G)`, one of the pairs `S(r), T(r)` with `r = s_i` or `r = t_j`, for each value of `c`
  that maximizes the optimal value of `LP(c)` ([`theorem3_computed`](../../Charikar2000/Section4/LinearProgram.lean#L451)). This is how the paper computes them.
- **The values of `c`.** `ratios V` is the set of the quotients `|S|/|T|` for nonempty `S, T ⊆ V`. Theorem 3 is proved for
  every set of values that contains them, since "`max_c`" does not say over which `c`.
- **The greedy algorithms.** [`GreedyRun`](../../palomar/Charikar2000/Challenge.lean#L109) and [`DirectedGreedyRun`](../../palomar/Charikar2000/Challenge.lean#L176) describe the executions: the lists of the sets that the
  algorithm can construct. The paper speaks of "the vertex of minimum degree"; there can be several, and the theorems are
  about every choice.
- **The assignment.** [`Assigns`](../../Charikar2000/Section3/Greedy.lean#L36) and [`DirectedAssigns`](../../Charikar2000/Section5/Greedy.lean#L50) follow the assignment of the edges along an execution. `d^max` is a
  maximum over `V`, and `0` for a graph without vertices.
- **The number of values.** "`O(n²)` possible values" is `|ratios V| ≤ n²`, "`Ω(n²)`" is `n² ≤ 4 |ratios V|`, and
  `O(log n / ε)` values are at most `8 log n / ε` of them, and at most `16 log n / ε` for the factor `2 + ε`, with the
  natural logarithm. A value `c` is within a factor `1 + ε` of a ratio `q` when `c ≤ (1 + ε) q` and `q ≤ (1 + ε) c`.
- **Running times.** The machine has registers and arrays of natural numbers and of real numbers. It copies, compares and
  addresses indirectly, adds or subtracts one from a natural number, and does the four operations on real numbers, each
  at unit cost, whatever the size of the numbers. No instruction rounds a real number or turns one into a natural number.
  The bounds are those of a real random-access machine: they count operations, and do not bound the size of the numbers
  that a program computes. "Polynomial time" for `d(G)` has this meaning too. A bound `O(f)` is one program and one constant for every input, whatever the rest of the memory holds.
  The logarithm is the integer part of the binary logarithm. The value `c` is given in a register: the paper does not say
  how `√c` is computed, and the program compares `c · d_S` with `d_T`.
- **"Better for sparse graphs"** (p. 89): if `m = o(n²)`, then `m + n log n = o(n²)`.
- **Weights.** "All the algorithms presented in this paper generalize": the linear programs have the objective
  `∑ w_ij x_ij`, the density is `∑ w_ij / |S|`, the degrees are sums of weights, and the theorems and the running times
  of the greedy algorithms are proved in this setting ([`weights`](../../Charikar2000/Section6.lean#L23) and the namespace `Charikar2000.Weighted`). The theorems for graphs without weights
  are derived from them.
- **"Any `α`-approximation algorithm for `d(G)`"** (p. 94): from a pair `S, T` with `d(G) ≤ α d(S, T)`, for a graph without
  loops, disjoint subsets with `d'(G) ≤ 4 α d(S', T')`, found in time `O(n + m)` ([`disjoint_approximation`](../../Charikar2000/Section6.lean#L199),
  [`disjoint_time`](../../Charikar2000/RunningTimes.lean#L176)).

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why |
| --- | --- | --- | --- |
| `d(G)` in polynomial time, [`maxDirectedDensity_time_polynomial`](../../Charikar2000/RunningTimes.lean#L198) | Theorem 3, and a polynomial algorithm for linear programs that is neither named nor cited (E1) | For each pair of sizes `a`, `b`, each edge is split into `32(n + 1)^7` copies, which are assigned to its ends. The load of a vertex is the number of its copies, times `a` for a tail and `b` for a head. A copy moves to the other end of its edge while the load there is less by more than `n + 1`; each move lowers an energy, so that there are polynomially many. The loads bound `d(S, T)` for `\|S\| = a`, `\|T\| = b` by the counting of Lemma 7. For a load `r` just below which there is no other load, the tails and heads of load at least `r` attain the bound up to an error less than the gap between two different densities | the paper gives no argument for the running time. Theorem 3 itself is proved as in the paper |
| Lemmas 2 and 6 | a contradiction from "no such `r`" | the densest of the sets `S(r)`, or of the pairs `S(r), T(r)`, with the same integrals | the inequality of the paper is not strict where these sets are empty (E2) |

The paper gives no argument for the following claims, or only a sketch, and their proofs are the formalization's:

- The optimal solution is a convex combination of integral solutions (p. 86). The coefficient of a nonempty `S` is `|S|`
  times the length of the set of the `r > 0` with `S(r) = S`, which is what the proof of Lemma 2 integrates. The rest,
  `1 - ∑ y_i`, is the coefficient of the zero solution, which counts as integral: it is optimal for a graph without edges
  ([`optimal_eq_convexCombination`](../../Charikar2000/Section2/LinearProgram.lean#L267)).
- The programs (7)-(10) and (18)-(22) are the duals of (1)-(5) and of `LP(c)` ([`dual_feasible_iff`](../../Charikar2000/Section3/Dual.lean#L92),
  [`directedDual_feasible_iff`](../../Charikar2000/Section5/Dual.lean#L90)).
- The pairs of Lemmas 6 and 9 need not satisfy `|S|/|T| = c` (pp. 91, 94): the graph with one edge between two vertices,
  and `c = 2` ([`levelSet_ratio_ne`](../../Charikar2000/Section4/LinearProgram.lean#L355), [`greedy_ratio_ne`](../../Charikar2000/Section5/Greedy.lean#L595)).
- Remarks 1 and 2, which name the lemma to modify: Lemmas 5 and 7 with a factor `1 + ε` ([`Weighted.lemma5_approx`](../../Charikar2000/Section4/LinearProgram.lean#L113),
  [`Weighted.lemma7_approx`](../../Charikar2000/Section5/Greedy.lean#L224)), and the powers of `1 + ε` as the values of `c` ([`guesses_spec`](../../Charikar2000/Section4/Ratios.lean#L140)).
- "`Ω(n²)` values of `c`" (p. 94): at least a quarter of the pairs of numbers up to `n` are coprime
  ([`le_ncard_ratios`](../../Charikar2000/Section4/Ratios.lean#L109)).
- The running times (pp. 89, 94). The programs do what the paper sketches: they keep the degrees, and in each iteration
  they find and remove a vertex of least degree and update the degrees of its neighbors, by reading all the degrees or
  with a heap.
- An `α`-approximation for `d(G)` gives an `O(α)`-approximation for `d'(G)` (p. 94): each vertex of `S ∩ T` stays in one of
  the two sets, chosen so that the expected number of edges after random choices for the others does not decrease
  ([`exists_disjoint`](../../Charikar2000/Section6.lean#L138)). The factor is 4.

## 8. What each result depends on

The table comes from [`scripts/Audit.lean`](../../scripts/Audit.lean): the results of the paper that each proof uses
directly. The names in `Weighted` are the forms for graphs with nonnegative weights, from which the others are derived.
"Heap" stands for the results of Section 2 on the operations of the heap.

| Result | Lean | Uses |
| --- | --- | --- |
| `2f(S)` is the average degree | [`two_mul_density`](../../Charikar2000/Section1.lean#L30) |  |
| `2f(G)` is the maximum average degree | [`two_mul_maxDensity`](../../Charikar2000/Section1.lean#L36) | `2f(S)` is the average degree |
| `d(S, T)` for `\|S\| = \|T\|` | [`directedDensity_of_card_eq`](../../Charikar2000/Section1.lean#L72) |  |
| `d(G)` in polynomial time | [`maxDirectedDensity_time_polynomial`](../../Charikar2000/RunningTimes.lean#L198) |  |
| Lemma 1 | [`lemma1`](../../Charikar2000/Section2/LinearProgram.lean#L192), [`Weighted.lemma1`](../../Charikar2000/Section2/LinearProgram.lean#L80) |  |
| Lemma 2 | [`lemma2`](../../Charikar2000/Section2/LinearProgram.lean#L199), [`Weighted.lemma2`](../../Charikar2000/Section2/LinearProgram.lean#L135) |  |
| the sets `S(r)`, p. 87 | [`levelSet_eq_empty_or`](../../Charikar2000/Section2/LinearProgram.lean#L51) |  |
| `r = y_i` is enough, p. 87 | [`lemma2_levels`](../../Charikar2000/Section2/LinearProgram.lean#L206), [`Weighted.lemma2_levels`](../../Charikar2000/Section2/LinearProgram.lean#L154) | Lemma 2; the sets `S(r)`, p. 87 |
| convex combinations, p. 86 | [`optimal_eq_convexCombination`](../../Charikar2000/Section2/LinearProgram.lean#L267) | Theorem 1; Lemma 1 |
| Theorem 1 | [`theorem1`](../../Charikar2000/Section2/LinearProgram.lean#L213), [`Weighted.theorem1`](../../Charikar2000/Section2/LinearProgram.lean#L171) | Lemma 2; Lemma 1 |
| Theorem 1, second part | [`theorem1_computed`](../../Charikar2000/Section2/LinearProgram.lean#L221), [`Weighted.theorem1_computed`](../../Charikar2000/Section2/LinearProgram.lean#L181) | `r = y_i` is enough, p. 87; Theorem 1 |
| Lemma 3 | [`lemma3`](../../Charikar2000/Section3/Greedy.lean#L275), [`Weighted.lemma3`](../../Charikar2000/Section3/Greedy.lean#L117) |  |
| invariant, p. 88 | [`Assigns.invariant`](../../Charikar2000/Section3/Greedy.lean#L46) |  |
| all edges assigned, p. 88 | [`Assigns.isAssignment`](../../Charikar2000/Section3/Greedy.lean#L99) | invariant, p. 88 |
| Lemma 4 | [`lemma4`](../../Charikar2000/Section3/Greedy.lean#L284), [`Weighted.lemma4`](../../Charikar2000/Section3/Greedy.lean#L232) | invariant, p. 88 |
| Theorem 2 | [`theorem2`](../../Charikar2000/Section3/Greedy.lean#L299), [`Weighted.theorem2`](../../Charikar2000/Section3/Greedy.lean#L251) | Lemma 3; all edges assigned, p. 88; Lemma 4 |
| `O(n²)`, p. 89 | [`greedy_time_quadratic`](../../Charikar2000/RunningTimes.lean#L61) | `f(G)` with weights, `O(n²)` |
| `O(m + n log n)`, p. 89 | [`greedy_time_heap`](../../Charikar2000/RunningTimes.lean#L74) | `f(G)` with weights, `O(m + n log n)` |
| better for sparse graphs, p. 89 | [`heap_bound_isLittleO`](../../Charikar2000/RunningTimes.lean#L87) |  |
| the dual (7)-(10) | [`dual_feasible_iff`](../../Charikar2000/Section3/Dual.lean#L92) |  |
| assignments as dual solutions, p. 89 | [`assignmentDual_feasible`](../../Charikar2000/Section3/Dual.lean#L145) |  |
| `O(n²)` ratios, p. 90 | [`ncard_ratios_le`](../../Charikar2000/Section4/Ratios.lean#L43) |  |
| Lemma 5 | [`lemma5`](../../Charikar2000/Section4/LinearProgram.lean#L324), [`Weighted.lemma5`](../../Charikar2000/Section4/LinearProgram.lean#L85) |  |
| Lemma 6 | [`lemma6`](../../Charikar2000/Section4/LinearProgram.lean#L333), [`Weighted.lemma6`](../../Charikar2000/Section4/LinearProgram.lean#L192) |  |
| the sets `S(r), T(r)`, p. 91 | [`levelSet_pair_eq_empty_or`](../../Charikar2000/Section4/LinearProgram.lean#L34) |  |
| `r = s_i, t_j` is enough, p. 91 | [`lemma6_levels`](../../Charikar2000/Section4/LinearProgram.lean#L340), [`Weighted.lemma6_levels`](../../Charikar2000/Section4/LinearProgram.lean#L260) | Lemma 6; the sets `S(r), T(r)`, p. 91 |
| `\|S\|/\|T\| ≠ c`, p. 91 | [`levelSet_ratio_ne`](../../Charikar2000/Section4/LinearProgram.lean#L355) |  |
| Theorem 3 | [`theorem3`](../../Charikar2000/Section4/LinearProgram.lean#L442), [`Weighted.theorem3`](../../Charikar2000/Section4/LinearProgram.lean#L293) | Lemma 5; Lemma 6 |
| Theorem 3, second part | [`theorem3_computed`](../../Charikar2000/Section4/LinearProgram.lean#L451), [`Weighted.theorem3_computed`](../../Charikar2000/Section4/LinearProgram.lean#L307) | Theorem 3; `r = s_i, t_j` is enough, p. 91 |
| `LP(c)` with rational data (E1) | [`directedLPFeasible_iff_rational`](../../Charikar2000/Section4/LinearProgram.lean#L399) |  |
| Remark 1, the values of `c` | [`guesses_spec`](../../Charikar2000/Section4/Ratios.lean#L140) |  |
| Remark 1, Lemma 5 modified | [`Weighted.lemma5_approx`](../../Charikar2000/Section4/LinearProgram.lean#L113) |  |
| Remark 1 | [`remark1`](../../Charikar2000/Section4/Ratios.lean#L225), [`Weighted.remark1`](../../Charikar2000/Section4/Ratios.lean#L205) | Lemma 6; Remark 1, Lemma 5 modified; `r = s_i, t_j` is enough, p. 91 |
| the dual (18)-(22) | [`directedDual_feasible_iff`](../../Charikar2000/Section5/Dual.lean#L90) |  |
| the dual bounds `d(S, T)`, p. 92 | [`directedDensity_le_directedDualValue`](../../Charikar2000/Section5/Dual.lean#L128) | Lemma 5; the dual (18)-(22) |
| assignments as dual solutions, p. 92 | [`directedAssignmentDual_feasible`](../../Charikar2000/Section5/Dual.lean#L150) |  |
| Lemma 7, by the dual | [`lemma7_dual`](../../Charikar2000/Section5/Dual.lean#L170) | the dual bounds `d(S, T)`, p. 92; assignments as dual solutions, p. 92 |
| Lemma 7 | [`lemma7`](../../Charikar2000/Section5/Greedy.lean#L547), [`Weighted.lemma7`](../../Charikar2000/Section5/Greedy.lean#L207) |  |
| invariant, p. 93 | [`DirectedAssigns.invariant`](../../Charikar2000/Section5/Greedy.lean#L65) |  |
| all edges assigned, p. 93 | [`DirectedAssigns.isDirectedAssignment`](../../Charikar2000/Section5/Greedy.lean#L133) | invariant, p. 93 |
| Lemma 8 | [`lemma8`](../../Charikar2000/Section5/Greedy.lean#L560), [`Weighted.lemma8`](../../Charikar2000/Section5/Greedy.lean#L373) | invariant, p. 93 |
| Lemma 9 | [`lemma9`](../../Charikar2000/Section5/Greedy.lean#L581), [`Weighted.lemma9`](../../Charikar2000/Section5/Greedy.lean#L417) | Lemma 8; Lemma 7; all edges assigned, p. 93 |
| `\|S\|/\|T\| ≠ c`, p. 94 | [`greedy_ratio_ne`](../../Charikar2000/Section5/Greedy.lean#L595) |  |
| Theorem 4 | [`theorem4`](../../Charikar2000/Section5/Greedy.lean#L639), [`Weighted.theorem4`](../../Charikar2000/Section5/Greedy.lean#L509) | Lemma 9 |
| `Ω(n²)` ratios, p. 94 | [`le_ncard_ratios`](../../Charikar2000/Section4/Ratios.lean#L109) | `O(n²)` ratios, p. 90 |
| Remark 2, Lemma 7 modified | [`Weighted.lemma7_approx`](../../Charikar2000/Section5/Greedy.lean#L224) | Lemma 7 |
| Remark 2 | [`remark2`](../../Charikar2000/Section5/Greedy.lean#L652), [`Weighted.remark2`](../../Charikar2000/Section5/Greedy.lean#L485) | Lemma 8; Remark 2, Lemma 7 modified; all edges assigned, p. 93 |
| `O(n²)`, p. 94 | [`directedGreedy_time_quadratic`](../../Charikar2000/RunningTimes.lean#L146) | `d(G)` with weights, `O(n²)` |
| `O(m + n log n)`, p. 94 | [`directedGreedy_time_heap`](../../Charikar2000/RunningTimes.lean#L160) | `d(G)` with weights, `O(m + n log n)` |
| `O(log n / ε)` values, p. 94 | [`greedy_two_add`](../../Charikar2000/Section5/Greedy.lean#L662) | Remark 1, the values of `c`; Remark 2 |
| weights, p. 94 | [`weights`](../../Charikar2000/Section6.lean#L23) | Theorem 1; Theorem 1, second part; Theorem 2; Theorem 3; Theorem 3, second part; Theorem 4 |
| `f(G)` with weights, `O(n²)` | [`Weighted.greedy_time_quadratic`](../../Charikar2000/RunningTimes.lean#L35) |  |
| `f(G)` with weights, `O(m + n log n)` | [`Weighted.greedy_time_heap`](../../Charikar2000/RunningTimes.lean#L46) | heap |
| `d(G)` with weights, `O(n²)` | [`Weighted.directedGreedy_time_quadratic`](../../Charikar2000/RunningTimes.lean#L110) |  |
| `d(G)` with weights, `O(m + n log n)` | [`Weighted.directedGreedy_time_heap`](../../Charikar2000/RunningTimes.lean#L127) | heap |
| `d'(G)`, p. 94 | [`disjoint_approximation`](../../Charikar2000/Section6.lean#L199) |  |
| `d'(G)`, the time | [`disjoint_time`](../../Charikar2000/RunningTimes.lean#L176) |  |

[`scripts/route_check.py`](../../scripts/route_check.py) compares the results that each proof uses with those that the
paper's proof cites. They agree but for the differences recorded in
[`route_differences.tsv`](route_differences.tsv), each with its reason.

## 9. Not formalized

- The comparisons with other algorithms (pp. 85, 86): the flow algorithms for `f(G)`, the `O(log n)`-approximations of
  Kannan and Vinay for `d(G)` and `f(G)`, and the results on the densest subgraph on `k` vertices. No proof uses them.
- The remarks on the web graph and its communities (pp. 84, 85), which are not mathematical claims.
- That there are "various ways of proving" that the greedy algorithm has the factor 2 (p. 88).
- The polynomial time of the exact computation of `d(G)` for a graph with weights. The linear programs with weights have
  the optimal value `d(G)`, and give the sets, as Section 6 of the paper says ([`weights`](../../Charikar2000/Section6.lean#L23)). The program that computes `d(G)`
  in polynomial time is for graphs without weights: its bound uses that the numbers of edges are integers. The paper gives
  no running time for the exact algorithms, with or without weights.
- The open questions of Section 6 (Section 11).

## 10. The paper in the literature

From the paper's own account and a search of 2026-12-26: the web, OpenAlex for the works that cite the paper, arXiv,
GitHub and the Archive of Formal Proofs. Several hundred works cite the paper; those below prove something about its
results or its questions. Works known only through another one, or through their abstract, are marked with it.

### Before the paper

- The density `f(G)` was computed exactly by minimum cuts and maximum flows: E. L. Lawler, *Combinatorial Optimization:
  Networks and Matroids*, Holt, Rinehart and Winston, 1976, Chapter 4 (through the paper); J.-C. Picard and M. Queyranne, "A network
  flow solution to some nonlinear 0-1 programming problems, with applications to graph theory", Networks 12 (1982),
  141–159, <https://doi.org/10.1002/net.3230120206> (abstract); A. V. Goldberg, "Finding a maximum density subgraph",
  report UCB/CSD-84-171 (1984), <https://www2.eecs.berkeley.edu/Pubs/TechRpts/1984/5956.html>; and G. Gallo, M. D.
  Grigoriadis and R. E. Tarjan, "A fast parametric maximum flow algorithm and applications", SIAM J. Comput. 18 (1989),
  30–55, <https://doi.org/10.1137/0218003>, by one parametric maximum flow. The paper cites Lawler and Gallo and
  coauthors.
- G. Kortsarz and D. Peleg, "Generating sparse 2-spanners", J. Algorithms 17 (1994), 222–236,
  <https://doi.org/10.1006/jagm.1994.1032> (read in the authors' version, Section 4.2), have the factor 2 for `f(G)`.
  They remove the vertices of degree less than a threshold `ρ`, again and again, and search for the largest `ρ` that
  leaves a subgraph. A subgraph of minimum degree `ρ` has the density `ρ/2` at least, and the densest subgraph survives
  for `ρ = f(G)`. The paper does not cite them. Its algorithm makes one pass, without a threshold, and its proof uses
  the dual of the linear program.
- D. W. Matula and L. L. Beck, "Smallest-last ordering and clustering and graph coloring algorithms", J. ACM 30 (1983),
  417–427, <https://doi.org/10.1145/2402.322385>, remove a vertex of least degree, again and again, in time `O(m + n)`,
  with lists of the vertices by degree. This is below the paper's `O(m + n log n)` for a graph without weights.
- Y. Asahiro, K. Iwama, H. Tamaki and T. Tokuyama, "Greedily finding a dense subgraph", J. Algorithms 34 (2000),
  203–221, <https://doi.org/10.1006/jagm.1999.1062>, analyze the same removals for a subgraph with a given number of
  vertices. The paper cites them.
- S. L. Hakimi, "On the degrees of the vertices of a directed graph", J. Franklin Inst. 279 (1965), 290–308,
  <https://doi.org/10.1016/0016-0032(65)90340-6> (through later papers, such as <https://arxiv.org/abs/1311.7082>), characterizes the graphs that have an
  orientation with given bounds on the in-degrees. Lemma 3 is the easy half: the least `d^max` of an assignment is
  `f(G)`, rounded up.
- R. Kannan and V. Vinay, "Analyzing the structure of large graphs", manuscript, 1999, define `d(S, T)` and give the
  `O(log n)`-approximation (through the paper: no copy was found).

New in the paper, as far as the search shows: the linear program for `f(G)` and its exactness, the analysis of the
greedy algorithm by the dual, the exact computation of `d(G)` and the factor 2 for it.

### Concurrent work

None was found.

### Since the paper

On `d(G)`:

- S. Khuller and B. Saha, "On finding dense subgraphs", ICALP 2009, 597–608,
  <https://doi.org/10.1007/978-3-642-02927-1_50>, compute `d(G)` by maximum flows, for each of the `n²` ratios. This
  answers a question of Section 6. They also give a short proof of Theorem 2: every vertex of a densest subgraph `S*` has
  at least `f(G)` neighbors in it, so that when the greedy algorithm removes the first vertex of `S*`, all the degrees
  are at least `f(G)`, and the density is at least `f(G)/2`.
- They claim, too, a factor 2 for `d(G)` in linear time, by a greedy algorithm without the values of `c`. This is wrong:
  C. Ma, Y. Fang, R. Cheng, L. V. S. Lakshmanan, W. Zhang and X. Lin, "Efficient algorithms for
  densest subgraph discovery on large directed graphs", SIGMOD 2020, 1051–1066,
  <https://doi.org/10.1145/3318464.3389697>, and "On directed densest subgraph discovery", ACM Trans. Database Syst. 46
  (2021), 13, <https://doi.org/10.1145/3483940>, give a counterexample, and report that the authors confirmed it.
  Theorem 4 is not concerned. The second article prints, in its Appendix A, a repair by Saha, for which it states the
  factor 2 in time `O(n (n + m))`. Ma and coauthors get the factor 2 in time `O(√m (n + m))`, from the pair of sets with the
  largest product of the two minimum degrees.
- S. Sawlani and J. Wang, "Near-optimal fully dynamic densest subgraph", STOC 2020,
  <https://arxiv.org/abs/1907.03037>, reduce `d(G)` to the density of undirected graphs with weights on the vertices, one
  graph for each value of `c`, and approximate it within `1 - ε` with `O(log n / ε)` of them, while edges come and go.
  R. Li and K. Quanrud, "Approximate fully dynamic directed densest subgraph", 2023, <https://arxiv.org/abs/2312.07827>
  (abstract), need less time for each change.
- C. Chekuri, K. Quanrud and M. R. Torres, "Densest subgraph: supermodularity, iterative peeling, and flow", SODA 2022,
  <https://doi.org/10.1137/1.9781611977073.64>, approximate `f(G)` and `d(G)` within `1 - ε` in time close to linear in
  `m`, and extend the greedy algorithm to supermodular functions.
- C. Ma, Y. Fang, R. Cheng, L. V. S. Lakshmanan and X. Han, "A convex-programming approach for efficient directed
  densest subgraph discovery", SIGMOD 2022, 845–859, <https://doi.org/10.1145/3514221.3517837> (abstract), have other
  linear programs for `d(G)`.
- In streams of edges: S. Mitrović and T. Pan, "Faster streaming and scalable algorithms for finding directed dense
  subgraphs in large graphs", 2023, <https://arxiv.org/abs/2311.10924> (abstract), have the factor `2 + ε` for `d(G)` in
  one pass over a stream in random order.
- Two preprints of 2026 claim more (abstracts): S. Mitrović and T. Pan, "Sparsification framework for directed densest
  subgraph", <https://arxiv.org/abs/2610.00846>, a factor `1 - ε` for `d(G)` in one pass over a stream, and M. Kapralov,
  J. Łącki, S. Lattanzi and G. Weissenberg, "Constant-factor local approximation for bipartite densest subgraph",
  <https://arxiv.org/abs/2610.24114>, a constant factor for `d(S, T)` in bipartite graphs by an algorithm that reads the
  graph near a vertex.

On `f(G)`:

- The factor 2 of Theorem 2 is the best possible for the greedy algorithm: Khuller and Saha state it, and P. Gudapati,
  E. Malaguti and M. Monaci, "In search of dense subgraphs: how good is greedy peeling?", Networks 77 (2021),
  572–586, <https://doi.org/10.1002/net.22034>, give a family of graphs, where the ties between vertices of least degree
  are broken against the algorithm.
- B. Bahmani, R. Kumar and S. Vassilvitskii, "Densest subgraph in streaming and MapReduce", PVLDB 5 (2012),
  <https://arxiv.org/abs/1201.6567>: the factor `2(1 + ε)` in `O(log n / ε)` passes, for `f(G)`, by the removal of all
  the vertices of low degree at once. For `d(G)` they do the same for each value of `c`, and values in a geometric
  progression cost a further factor, its ratio at most.
- D. Boob and coauthors, "Flowless: extracting densest subgraphs without flow computations", WWW 2020,
  <https://arxiv.org/abs/1910.07087>, repeat the greedy algorithm with the loads of the earlier passes; that the density
  found tends to `f(G)` is proved by Chekuri, Quanrud and Torres. E. Harb, K. Quanrud and C. Chekuri, "Faster and
  scalable algorithms for densest subgraph and decomposition", NeurIPS 2022,
  <https://proceedings.neurips.cc/paper_files/paper/2022/hash/ac8fbba029dadca99d6b8c3f913d3ed6-Abstract-Conference.html>,
  solve the dual (7)-(10) with a quadratic
  objective.
- T. Lanciano, A. Miyauchi, A. Fazzone and F. Bonchi, "A survey on the densest subgraph problem and its variants", ACM
  Comput. Surv. 56 (2024), 208, <https://arxiv.org/abs/2303.14467>, print the right dual of (1)-(5) (E3).

On the densest subgraph on `k` vertices, whose approximability the paper calls "a very interesting open question":

- A. Bhaskara, M. Charikar, E. Chlamtac, U. Feige and A. Vijayaraghavan, "Detecting high log-densities", STOC 2010,
  <https://doi.org/10.1145/1806689.1806719>, approximate it within `n^{1/4+ε}`.
- P. Manurangsi, "Almost-polynomial ratio ETH-hardness of approximating densest k-subgraph", STOC 2017, 954–961,
  <https://doi.org/10.1145/3055399.3055412>, excludes a factor `n^{1/(log log n)^c}` under the exponential time
  hypothesis, which manuscripts of 2026 claim to refute. The revision of 2026, <https://arxiv.org/abs/1611.05991>,
  excludes the factor `2^{(log n)^{1-ε}}` under a weaker hypothesis on the time for 3SAT.

The search found no work that settles the complexity of `d'(G)`, with disjoint `S` and `T`. Ma and coauthors (2021) list
the problem of finding such sets among the directions for future work. The search found no published correction of the findings of Section 3.

### Formalizations

None was found of the densest subgraph problem, of the greedy algorithm or of the paper's linear programs, in Lean,
Isabelle, Rocq, Dafny or Why3. The nearest:

- L. Hupel, "Properties of random graphs: subgraph containment", Archive of Formal Proofs,
  <https://www.isa-afp.org/entries/Random_Graph_Subgraph_Threshold.html> (Isabelle/HOL), defines `f(G)`, as the maximum
  density of a subgraph, and proves that it is attained.
- [lean4-nagamochi1992](https://github.com/formal-network-science/lean4-nagamochi1992) (Lean 4) has the machine that the
  one here extends and the heap of Section 2.
- [CSLib Frontier](https://github.com/cslib-community/cslib-frontier) (Lean 4) has weak and strong duality of linear
  programs, Fibonacci heaps as programs of a word RAM, and Khachiyan's theorem that the feasibility of a system of linear
  inequalities with rational data is decided in polynomial time
  ([`rationalLPFeasibility_mem_P`](https://github.com/cslib-community/cslib-frontier/blob/c9eb7a05c1f944535e55e504deb3ea16a3852983/CslibFrontier/Computability/Complexity/Problems/LinearProgramming/Khachiyan.lean)).
  They are not used here.

## 11. What's next

### Open directions

- *Disjoint sets.* What is the complexity of computing `d'(G)`? The paper asks it (p. 94). The exact algorithm rounds by
  the sets `S(r)` and `T(r)`, which can meet, and no linear constraint on `s` and `t` keeps them apart. The factor 4 of
  [`disjoint_approximation`](../../Charikar2000/Section6.lean#L199) is not the best: the same random choices give `d(G) ≤ 2 d'(G)` for a graph without loops, and
  the complete graphs, where `d(G)/d'(G)` tends to 2, show that no smaller factor will do. Checked on paper.
- *Fewer values of `c` for the greedy algorithm.* If the greedy algorithm runs for `c'` and `|S|/|T| = c`, Lemmas 7 and 8
  give `d(S, T) ≤ (√(c/c') + √(c'/c)) v`. The factor is `2 + O(δ²)` for `c'` within a factor `1 + δ` of `c`, so that
  `O(log n / √ε)` values are enough for `2 + ε`, where Remark 2 has `O(log n / ε)`. Checked on paper.
- *The number of values of `c` for an exact algorithm.* The algorithm of Theorem 3 solves a linear program for every
  possible ratio, of which there are at least `n²/4`, and the program of Section 7 goes through all pairs of sizes ([`le_ncard_ratios`](../../Charikar2000/Section4/Ratios.lean#L109)).

### Simpler proofs

| Result | The paper's argument | A simpler one | What it saves |
| --- | --- | --- | --- |
| Lemmas 2 and 6 | a contradiction from "no such `r`" | integrate `\|E(r)\| ≤ v' \|S(r)\|` for the largest density `v'` of the sets `S(r)`, as the formal proofs do | the case of the empty `S(r)` (E2) |
| Theorem 4 with Remark 2 | Lemma 7 and then a version of it with a factor `1 + ε` | the inequality `d(S, T) ≤ (√(c/c') + √(c'/c)) v` above gives both, and Lemma 9 is the case `c' = c`. Checked on paper | the second version of Lemma 7 |
| The exact computation of `d(G)` | linear programs | the level sets of balanced loads. For sizes `a` and `b`, assign the edges, or enough copies of them, so that no edge can move to an end with a clearly smaller load, where the loads of the tails count `a` times and those of the heads `b` times ([`Exact.exists_level`](../../Charikar2000/Programs/Exact/Rounding.lean), proved) | linear programs and their solution |

### The formalization

- [`Machine/`](../../Charikar2000/Machine) is the machine of lean4-nagamochi1992 with the four operations on real numbers
  instead of the addition alone. [`wp_embed`](../../Charikar2000/Machine/Embed.lean#L146) runs a program of that machine here. Another formalization of an algorithm
  with fractions can use it.
- [`Programs/Queue.lean`](../../Charikar2000/Programs/Queue.lean) is an interface of a priority queue with amortized
  costs, with two instances: a scan of all the keys, and the heap. The algorithms of Dijkstra and Prim need the same
  operations.
- Lists of the vertices by degree would give the time `O(m + n)` for a graph without weights, as Matula and Beck do.
- CSLib Frontier proves that the feasibility of linear programs with rational data is decided in polynomial time
  (Section 10). With [`directedLPFeasible_iff_rational`](../../Charikar2000/Section4/LinearProgram.lean#L399), and the step from feasibility to an optimal solution, this would
  formalize the paper's own way to `d(G)`, in a model of computation that counts bits.
- [`Basic/`](../../Charikar2000/Basic) holds the integrals over levels and the duals of linear programs in canonical
  form. The first could go to Mathlib; CSLib Frontier has the second, for ordered fields.
