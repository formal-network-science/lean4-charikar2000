module

public import Charikar2000.Machine.Basic
public import Charikar2000.Programs.Exact.Main
public import Charikar2000.Section6
public import Mathlib.Analysis.Asymptotics.Defs

/-! # The running times

A bound `O(f)` on the running time of a computation is stated as follows: there are one program `P`
and one constant `C` such that, for every input, `P` halts within `C · f` steps with the right
output. The input is a graph on the vertices `0, …, n - 1` with `m` edges, given by the two arrays
of the ends of the edges; the rest of the memory is arbitrary, so that a program has to initialize
what it uses.

A program takes at least one step, and the bounds of the paper are `0` for some graphs with at most
one vertex: `f + 1` stands for `f`. -/

@[expose] public section

namespace Charikar2000

open Finset

variable {n : ℕ}

/-! ### Weights in the memory -/

/-- The memory holds the graph `G` with the weights `w`: the weight of the edge number `k` is the
entry `k` of the array `w`. -/
structure Memory.HoldsWeightedGraph (s : Memory) (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℝ) : Prop extends s.HoldsGraph G where
  weight : ∀ i j, G.Adj i j → ∀ k < s.nat "m",
    s(s.natArray "u" k, s.natArray "v" k) = s(i.val, j.val) → s.realArray "w" k = w s(i, j)

/-- The memory holds the directed graph `G` with the weights `w`. -/
structure Memory.HoldsWeightedDigraph (s : Memory) (G : Digraph (Fin n))
    (w : Fin n → Fin n → ℝ) : Prop extends s.HoldsDigraph G where
  weight : ∀ i j, G.Adj i j → ∀ k < s.nat "m",
    s.natArray "u" k = i → s.natArray "v" k = j → s.realArray "w" k = w i j

/-! ### The greedy algorithm for `f(G)` -/

/-- **Section 6** (`sec6:weights.time.quadratic`). For a graph with weights, the greedy algorithm
for `f(G)` can be implemented to run in `O(n²)` time. -/
theorem Weighted.greedy_time_quadratic : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ)
    (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), IsWeight G w →
      ∀ s : Memory, s.HoldsWeightedGraph G w → ∃ t s', Runs P s t s' ∧ t ≤ C * (n ^ 2 + 1) ∧
        IsGreedyOutput G w (s'.marked n "S") := by
  sorry

/-- **Section 6** (`sec6:weights.time.heap`). For a graph with weights, the greedy algorithm for
`f(G)` can be implemented to run in `O(m + n log n)` time. -/
theorem Weighted.greedy_time_heap : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ)
    (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), IsWeight G w →
      ∀ s : Memory, s.HoldsWeightedGraph G w → ∃ t s', Runs P s t s' ∧
        t ≤ C * (#(inducedEdges G univ) + n * Nat.log 2 n + 1) ∧
          IsGreedyOutput G w (s'.marked n "S") := by
  sorry

/-- **Section 3** (`sec3:time.quadratic`). The greedy algorithm for `f(G)` can be implemented to
run in `O(n²)` time for a graph with `n` vertices. The program returns the set `S` as the array
`S`. -/
theorem greedy_time_quadratic : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (s : Memory), s.HoldsGraph G → ∃ t s', Runs P s t s' ∧ t ≤ C * (n ^ 2 + 1) ∧
      IsGreedyOutput G (s'.marked n "S") := by
  sorry

/-- **Section 3** (`sec3:time.heap`). Using a heap, the greedy algorithm for `f(G)` runs in
`O(m + n log n)` time for a graph with `n` vertices and `m` edges. -/
theorem greedy_time_heap : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (s : Memory), s.HoldsGraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (#(inducedEdges G univ) + n * Nat.log 2 n + 1) ∧
        IsGreedyOutput G (s'.marked n "S") := by
  sorry

/-- **Section 3** (`sec3:time.sparse`). The bound `O(m + n log n)` is better than `O(n²)` for sparse
graphs: if the number of edges is `o(n²)`, then so is the bound. -/
theorem heap_bound_isLittleO {m : ℕ → ℕ} (hm : (fun n => (m n : ℝ)) =o[.atTop] fun n => (n : ℝ) ^ 2) :
    (fun n => ((m n + n * Nat.log 2 n + 1 : ℕ) : ℝ)) =o[.atTop] fun n => (n : ℝ) ^ 2 := by
  sorry

/-! ### The greedy algorithm for `d(G)` -/

/-- **Section 6** (`sec6:weights.time.directed.quadratic`). For a graph with weights, the greedy
algorithm for `d(G)` for a particular value of `c` can be implemented to run in `O(n²)` time. -/
theorem Weighted.directedGreedy_time_quadratic : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ)
    (G : Digraph (Fin n)) (w : Fin n → Fin n → ℝ), IsDirectedWeight G w → ∀ c : ℝ, 0 < c →
      ∀ s : Memory, s.HoldsWeightedDigraph G w → s.real "c" = c → ∃ t s', Runs P s t s' ∧
        t ≤ C * (n ^ 2 + 1) ∧
          IsDirectedGreedyOutput G w {c} (s'.marked n "S") (s'.marked n "T") := by
  sorry

/-- **Section 6** (`sec6:weights.time.directed.heap`). For a graph with weights, the greedy
algorithm for `d(G)` for a particular value of `c` can be implemented to run in `O(m + n log n)`
time. -/
theorem Weighted.directedGreedy_time_heap : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ)
    (G : Digraph (Fin n)) (w : Fin n → Fin n → ℝ), IsDirectedWeight G w → ∀ c : ℝ, 0 < c →
      ∀ s : Memory, s.HoldsWeightedDigraph G w → s.real "c" = c → ∃ t s', Runs P s t s' ∧
        t ≤ C * (#(edgesBetween G univ univ) + n * Nat.log 2 n + 1) ∧
          IsDirectedGreedyOutput G w {c} (s'.marked n "S") (s'.marked n "T") := by
  sorry

/-- **Section 5.2** (`sec5:time.quadratic`). The greedy algorithm for `d(G)` for a particular value
of `c` can be implemented to run in `O(n²)` time. The value `c` is given in a register, and the
program returns the pair `S, T` as the arrays `S` and `T`. -/
theorem directedGreedy_time_quadratic : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : Digraph (Fin n))
    (c : ℝ), 0 < c → ∀ s : Memory, s.HoldsDigraph G → s.real "c" = c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (n ^ 2 + 1) ∧ IsDirectedGreedyOutput G {c} (s'.marked n "S") (s'.marked n "T") := by
  sorry

/-- **Section 5.2** (`sec5:time.heap`). Using heaps, the greedy algorithm for `d(G)` for a
particular value of `c` runs in `O(m + n log n)` time. -/
theorem directedGreedy_time_heap : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : Digraph (Fin n))
    (c : ℝ), 0 < c → ∀ s : Memory, s.HoldsDigraph G → s.real "c" = c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (#(edgesBetween G univ univ) + n * Nat.log 2 n + 1) ∧
        IsDirectedGreedyOutput G {c} (s'.marked n "S") (s'.marked n "T") := by
  sorry

/-! ### Disjoint sets -/

/-- **Section 6** (`sec6:disjoint.time`). The disjoint sets of `disjoint_approximation` can be
computed from the sets `S` and `T`, given as arrays, in `O(n + m)` time. -/
theorem disjoint_time : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : Digraph (Fin n)) (s : Memory),
    s.HoldsDigraph G → ∃ t s', Runs P s t s' ∧ t ≤ C * (n + #(edgesBetween G univ univ) + 1) ∧
      s'.marked n "S'" ⊆ s.marked n "S" ∧ s'.marked n "T'" ⊆ s.marked n "T" ∧
        Disjoint (s'.marked n "S'") (s'.marked n "T'") ∧
          directedDensity (withoutLoops G) (s.marked n "S") (s.marked n "T") ≤
            4 * directedDensity G (s'.marked n "S'") (s'.marked n "T'") := by
  sorry

/-! ### The exact computation of `d(G)` -/

/-- **Abstract, Section 1.1** (`sec1:polynomial`). The complexity of computing `d(G)` exactly: a
program finds sets `S, T` that maximize `d(S, T)` in polynomial time. -/
theorem maxDirectedDensity_time_polynomial : ∃ (P : Program) (C k : ℕ), ∀ (n : ℕ)
    (G : Digraph (Fin n)) (s : Memory), s.HoldsDigraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (n + 1) ^ k ∧
        directedDensity G (s'.marked n "S") (s'.marked n "T") = maxDirectedDensity G :=
  exact_time

end Charikar2000
