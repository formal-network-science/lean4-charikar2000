module

public import Charikar2000.RunningTimes
public import Charikar2000.Section5.Dual
public import Charikar2000.Section3.Dual

/-! # Charikar 2000: the proofs of the statements of record

Each theorem of `Charikar2000.Challenge`, restated word for word in the namespace
`Charikar2000Challenge` and proved from the library, of which this module is the entry point. -/

@[expose] public section

open Charikar2000

namespace Charikar2000Challenge

open Finset Set

/-! ### The undirected density -/

/-- **Theorem 1**. The maximum of `f(S)` is the value of the optimal solution of the linear program
(1)-(5). -/
theorem theorem1 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∃ x y, LPOptimal G x y) ∧ ∀ x y, LPOptimal G x y → maxDensity G = lpValue G x :=
  Charikar2000.theorem1 G

/-- **Theorem 1**. A set `S` maximizing `f(S)` can be computed from the optimal solution of the
linear program: one of the sets `S(y_i)`, for `i ∈ V`, maximizes `f`. -/
theorem theorem1_computed {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {x : Sym2 V → ℝ} {y : V → ℝ} (h : LPOptimal G x y) :
    ∃ i, density G (levelSet y (y i)) = maxDensity G :=
  Charikar2000.theorem1_computed h

/-- **Theorem 2**. The greedy algorithm gives a 2-approximation for `f(G)`: it returns a set, and
each set that it can return has at least half of the maximum density. -/
theorem theorem2 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∃ S, IsGreedyOutput G S) ∧ ∀ S, IsGreedyOutput G S → maxDensity G ≤ 2 * density G S :=
  Charikar2000.theorem2 G

/-! ### The directed density -/

/-- **Theorem 3**. Each `LP(c)` has an optimal solution, and the maximum of `d(S, T)` is the maximum
over `c` of its value. Here `c` ranges over any set `C` that contains the possible values of the
ratio `|S| / |T|`: over these values, as in the algorithm, or over all positive numbers. -/
theorem theorem3 {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V) {C : Set ℝ}
    (hC : ratios V ⊆ C) :
    (∀ c, ∃ x s t, DirectedLPOptimal G c x s t) ∧
      IsGreatest {v | ∃ c ∈ C, ∃ x s t, DirectedLPOptimal G c x s t ∧ v = directedLPValue G x}
        (maxDirectedDensity G) :=
  ⟨Charikar2000.exists_directedLPOptimal G, Charikar2000.theorem3 G hC⟩

/-- **Theorem 3**. Sets `S, T` maximizing `d(S, T)` can be computed from the optimal solutions to
the linear programs `LP(c)`: for each `c` that maximizes the optimal value, one of the pairs
`S(r), T(r)` of the solution, with `r = s_i` or `r = t_j`, maximizes `d`. -/
theorem theorem3_computed {V : Type*} [Fintype V] [Nonempty V] {G : Digraph V} {C : Set ℝ}
    (hC : ratios V ⊆ C) {x : ℝ → V → V → ℝ} {s t : ℝ → V → ℝ}
    (h : ∀ c ∈ C, DirectedLPOptimal G c (x c) (s c) (t c)) {c : ℝ} (hc : c ∈ C)
    (hmax : ∀ c' ∈ C, directedLPValue G (x c') ≤ directedLPValue G (x c)) :
    ∃ r ∈ range (s c) ∪ range (t c),
      directedDensity G (levelSet (s c) r) (levelSet (t c) r) = maxDirectedDensity G :=
  Charikar2000.theorem3_computed hC h hc hmax

/-- **Theorem 4**. The greedy algorithm, run for each possible value of the ratio `|S| / |T|`, gives
a 2-approximation for `d(G)`: it returns a pair of sets, and each pair that it can return has at
least half of the maximum density. -/
theorem theorem4 {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V) :
    (∃ S T, IsDirectedGreedyOutput G (ratios V) S T) ∧
      ∀ S T, IsDirectedGreedyOutput G (ratios V) S T →
        maxDirectedDensity G ≤ 2 * directedDensity G S T :=
  Charikar2000.theorem4 G

/-- **Section 5.2**. To get a `(2 + ε)`-approximation, it is enough to run the greedy algorithm for
`O(log n / ε)` values of `c`. -/
theorem greedy_two_add {V : Type*} [Fintype V] {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hV : 2 ≤ Fintype.card V) :
    ∃ C : Finset ℝ, #C ≤ 16 * (Real.log (Fintype.card V) / ε) ∧ (∀ c ∈ C, 0 < c) ∧
      ∀ G : Digraph V, (∃ S T, IsDirectedGreedyOutput G C S T) ∧
        ∀ S T, IsDirectedGreedyOutput G C S T →
          maxDirectedDensity G ≤ (2 + ε) * directedDensity G S T :=
  Charikar2000.greedy_two_add hε hε' hV

/-! ### The running times -/

/-- The machine is deterministic. -/
theorem runs_unique {P : Program} {s s₁ s₂ : Memory} {t₁ t₂ : ℕ} (h₁ : Runs P s t₁ s₁)
    (h₂ : Runs P s t₂ s₂) : t₁ = t₂ ∧ s₁ = s₂ :=
  Charikar2000.runs_unique h₁ h₂

/-- **Section 3**. The greedy algorithm for `f(G)` can be implemented to run in `O(n²)` time for a
graph with `n` vertices. The program returns the set `S` as the array `S`. -/
theorem greedy_time_quadratic : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (s : Memory), s.HoldsGraph G → ∃ t s', Runs P s t s' ∧ t ≤ C * (n ^ 2 + 1) ∧
      IsGreedyOutput G (s'.marked n "S") :=
  Charikar2000.greedy_time_quadratic

/-- **Section 3**. Using a heap, the greedy algorithm for `f(G)` runs in `O(m + n log n)` time for a
graph with `n` vertices and `m` edges. -/
theorem greedy_time_heap : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (s : Memory), s.HoldsGraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (#(inducedEdges G univ) + n * Nat.log 2 n + 1) ∧
        IsGreedyOutput G (s'.marked n "S") :=
  Charikar2000.greedy_time_heap

/-- **Section 5.2**. The greedy algorithm for `d(G)` for a particular value of `c` can be
implemented to run in `O(n²)` time. The value `c` is given in a register, and the program returns
the pair `S, T` as the arrays `S` and `T`. -/
theorem directedGreedy_time_quadratic : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : Digraph (Fin n))
    (c : ℝ), 0 < c → ∀ s : Memory, s.HoldsDigraph G → s.real "c" = c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (n ^ 2 + 1) ∧ IsDirectedGreedyOutput G {c} (s'.marked n "S") (s'.marked n "T") :=
  Charikar2000.directedGreedy_time_quadratic

/-- **Section 5.2**. Using heaps, the greedy algorithm for `d(G)` for a particular value of `c` runs
in `O(m + n log n)` time. -/
theorem directedGreedy_time_heap : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : Digraph (Fin n))
    (c : ℝ), 0 < c → ∀ s : Memory, s.HoldsDigraph G → s.real "c" = c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (#(edgesBetween G univ univ) + n * Nat.log 2 n + 1) ∧
        IsDirectedGreedyOutput G {c} (s'.marked n "S") (s'.marked n "T") :=
  Charikar2000.directedGreedy_time_heap

/-- **Abstract, Section 1.1**. The complexity of computing `d(G)` exactly: a program finds sets
`S, T` that maximize `d(S, T)` in polynomial time. -/
theorem maxDirectedDensity_time_polynomial : ∃ (P : Program) (C k : ℕ), ∀ (n : ℕ)
    (G : Digraph (Fin n)) (s : Memory), s.HoldsDigraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (n + 1) ^ k ∧
        directedDensity G (s'.marked n "S") (s'.marked n "T") = maxDirectedDensity G :=
  Charikar2000.maxDirectedDensity_time_polynomial

end Charikar2000Challenge
