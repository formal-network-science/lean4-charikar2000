# Charikar 2000, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-charikar2000/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-charikar2000/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Moses Charikar, "Greedy Approximation Algorithms for Finding Dense Components in a Graph",
APPROX 2000, Lecture Notes in Computer Science 1913, 84–95, <https://doi.org/10.1007/3-540-44436-X_10>. It belongs to
the hub [lean4-netsci-dense-subgraphs](https://github.com/formal-network-science/lean4-netsci-dense-subgraphs) (Dense
subgraphs), in the collection rooted at [lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

Which part of a network has the most links for its size? For an undirected graph, the density of a set `S` of vertices is
`f(S) = |E(S)|/|S|`, half of the average degree inside `S`, and `f(G)` is its maximum. For a directed graph, Kannan and
Vinay proposed `d(S, T) = |E(S, T)|/√(|S||T|)` for the links from a set `S` of hubs to a set `T` of authorities, and
`d(G)` is its maximum over the pairs. The paper computes both exactly by linear programming, and within a factor 2 by
removing a vertex of least degree again and again.

Every mathematical claim that the paper makes itself is formalized and proved, and so is the one result that it takes
from the literature. The linear programs, and the greedy algorithms with their running times, are also proved right for
graphs with nonnegative weights. The running times are theorems about programs of a random-access machine with unit costs,
which this repository defines. The numbered results are stated as printed. The two dual linear programs are misprinted (E3
and E5 below), without effect on the results.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 1, pp. 85–86: the densities | proved |
| Section 2, pp. 86–87: the linear program for `f(G)`, Lemmas 1 and 2, Theorem 1 | proved |
| Section 3, pp. 87–89: the greedy algorithm for `f(G)`, Lemmas 3 and 4, Theorem 2, its running times, the dual | proved; the dual in corrected form (E3) |
| Section 4, pp. 89–91: the linear programs for `d(G)`, Lemmas 5 and 6, Theorem 3, Remark 1 | proved |
| Section 5, pp. 91–94: the greedy algorithm for `d(G)`, Lemmas 7 to 9, Theorem 4, Remark 2, its running times, the dual | proved; the dual in corrected form (E5) |
| Section 6, p. 94: weights; disjoint sets | proved |
| Abstract, p. 84: the complexity of computing `d(G)` exactly | proved, by another algorithm than the paper's (E1) |
| Cited result: a heap with the time bounds of Fibonacci heaps | proved |

## Main results

`n` is the number of vertices and `m` that of edges. All of these results are in the Challenge,
[`Challenge.lean`](palomar/Charikar2000/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 | [`theorem1`](Charikar2000/Section2/LinearProgram.lean#L213), [`theorem1_computed`](Charikar2000/Section2/LinearProgram.lean#L221) | `f(G)` is the optimal value of a linear program, and one of the sets `{i : y_i ≥ y_j}` of an optimal solution has the maximum density |
| Theorem 2 | [`theorem2`](Charikar2000/Section3/Greedy.lean#L299) | the greedy algorithm returns a set with at least half of the density `f(G)` |
| Theorem 3 | [`theorem3`](Charikar2000/Section4/LinearProgram.lean#L442), [`theorem3_computed`](Charikar2000/Section4/LinearProgram.lean#L451) | `d(G)` is the largest of the optimal values of the linear programs `LP(c)`, for the ratios `c = \|S\|/\|T\|`, and the solution of a program with the largest value gives sets of maximum density in the same way |
| Theorem 4 | [`theorem4`](Charikar2000/Section5/Greedy.lean#L639) | the greedy algorithm for `d(G)`, run for each ratio `c`, returns a pair with at least half of the density `d(G)` |
| Section 5.2 | [`greedy_two_add`](Charikar2000/Section5/Greedy.lean#L662) | `O(log n / ε)` values of `c` give a factor `2 + ε` |
| Sections 3 and 5.2 | [`greedy_time_quadratic`](Charikar2000/RunningTimes.lean#L61), [`greedy_time_heap`](Charikar2000/RunningTimes.lean#L75), [`directedGreedy_time_quadratic`](Charikar2000/RunningTimes.lean#L148), [`directedGreedy_time_heap`](Charikar2000/RunningTimes.lean#L162) | the greedy algorithms run in time `O(n²)`, and `O(m + n log n)` with a heap, for one value of `c` in the directed case |
| Abstract | [`maxDirectedDensity_time_polynomial`](Charikar2000/RunningTimes.lean#L199) | a program finds sets that maximize `d(S, T)` in polynomial time |

Every claim of the paper with its Lean name and its dependencies is in
[`REPORT.md`](docs/Charikar2000/REPORT.md), Section 8.

## What the audit found

| | Finding |
| --- | --- |
| E5 | The dual of `LP(c)` is misprinted: (21) has `α_ij` for `β_ij`, and (22) omits `β_ij ≥ 0`. As printed, it has the value 0 for every graph |
| E3 | The dual of the linear program for `f(G)` omits `β_ij ≥ 0`, and does not bound `f(G)` as printed |
| E1 | That `d(G)` is computed in polynomial time rests on a fact that the paper neither states nor cites, for linear programs whose data are irrational as printed. The claim holds |
| E2 | The contradiction in the proofs of Lemmas 2 and 6 needs an inequality that is not strict where the sets are empty. The lemmas hold |

The full list is in [`REPORT.md`](docs/Charikar2000/REPORT.md), Sections 3 and 4. The proofs follow the paper's, except
for the departures of Section 7: the polynomial time of the exact computation of `d(G)`, for which the paper gives no argument,
and the repaired step of Lemmas 2 and 6 (E2).

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the modules it uses
  from the libraries it requires beyond Mathlib, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof
  cites; the differences, with their reasons, are in
  [`route_differences.tsv`](docs/Charikar2000/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- The statements, the proofs, the findings and the account of the literature were checked against the paper and the
  sources by AI reviewers other than their writers. No person has reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | graphs, finite sums, the real numbers, integrals |
| [Algorithm Analysis](https://github.com/vltanh/lean4-algorithm-analysis) (`AlgorithmAnalysis`) | the real RAM: programs, their semantics, a logic for their running times, and the heap |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`), [lean4-netsci-dense-subgraphs](https://github.com/formal-network-science/lean4-netsci-dense-subgraphs) (`NetSciDenseSubgraphs`) | the libraries of the collection and of the hub, which every paper of the hub requires |

## Palomar

The submission is in [`palomar/Charikar2000/`](palomar/Charikar2000):
[`Challenge.lean`](palomar/Charikar2000/Challenge.lean) states the theorems of record in Mathlib's vocabulary,
[`Solution.lean`](palomar/Charikar2000/Solution.lean) proves them from the library, and
[`comparator.json`](palomar/Charikar2000/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Charikar2000/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Charikar2000/`](Charikar2000) | the paper's library: `Defs` (the definitions of the Challenge), `Section1` to `Section6`, `RunningTimes` |
| [`Charikar2000/Weighted/`](Charikar2000/Weighted) | the definitions for graphs with weights, in which the proofs are made |
| [`Charikar2000/Machine.lean`](Charikar2000/Machine.lean) | the machine of the statements, and the translation of the programs of Algorithm Analysis to it |
| [`Charikar2000/Programs/`](Charikar2000/Programs) | the greedy algorithms as programs, a priority queue, the program for disjoint sets, and in `Exact/` the exact computation of `d(G)` |
| [`Charikar2000/Basic/`](Charikar2000/Basic) | general mathematics: integrals over levels, linear programs and their duals |
| [`Charikar2000/External/`](Charikar2000/External) | the cited result |
| [`palomar/Charikar2000/`](palomar/Charikar2000) | the Palomar submission |
| [`docs/Charikar2000/`](docs/Charikar2000) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- `f(G)` was known to be computed by maximum flows: Lawler (1976), Picard and Queyranne (1982), Goldberg (1984), Gallo, Grigoriadis and
  Tarjan (1989). Kortsarz and Peleg (1994) had the factor 2 for `f(G)` by removing vertices of low degree with a
  threshold; the paper does not mention them. The linear programs, the analysis by the dual and the results on `d(G)`
  are new in the paper.
- Khuller and Saha (2009) computed `d(G)` by maximum flows, as the paper asks. Their linear-time greedy algorithm for
  `d(G)` does not have the factor 2 that they state, as Ma and coauthors showed (2020). Theorem 4 is not concerned.
- The search found no other formalization of the densest subgraph problem.
- The full account, with sources, is in [`REPORT.md`](docs/Charikar2000/REPORT.md), Section 10; what could come next is
  in its Section 11.
- Written by Claude Code (Claude Opus 5.6, and 5.5 for one check) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of The-Anh Vu-Le, who
  maintains it. Details in [`CREDITS.md`](docs/Charikar2000/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
