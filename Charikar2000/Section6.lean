module

public import Charikar2000.Section2.LinearProgram
public import Charikar2000.Section3.Greedy
public import Charikar2000.Section5.Greedy

/-! # Section 6: weights on the edges, and disjoint sets -/

@[expose] public section

namespace Charikar2000

open Finset Set

variable {V : Type*} [Fintype V]

/-! ### Weights -/

/-- **Section 6** (`sec6:weights`). All the algorithms presented in the paper generalize to the
setting where edges have (nonnegative) weights: the exact algorithms for `f(G)` and `d(G)` by linear
programming, and the greedy algorithms with their approximation ratio of 2. The running times of the
greedy algorithms for weighted graphs are in `Charikar2000.RunningTimes`. -/
theorem weights [Nonempty V] :
    (∀ (G : SimpleGraph V) (w : Sym2 V → ℝ), Weighted.IsWeight G w →
      ((∃ x y, Weighted.LPOptimal G w x y) ∧ ∀ x y, Weighted.LPOptimal G w x y →
        Weighted.lpValue G w x = Weighted.maxDensity G w ∧
          ∃ i, Weighted.density G w (levelSet y (y i)) = Weighted.maxDensity G w) ∧
      ((∃ S, Weighted.IsGreedyOutput G w S) ∧ ∀ S, Weighted.IsGreedyOutput G w S →
        Weighted.maxDensity G w ≤ 2 * Weighted.density G w S)) ∧
    ∀ (G : Digraph V) (w : V → V → ℝ), Weighted.IsDirectedWeight G w →
      ((∀ c, ∃ x s t, Weighted.DirectedLPOptimal G w c x s t) ∧
        IsGreatest {v | ∃ c ∈ ratios V, ∃ x s t, Weighted.DirectedLPOptimal G w c x s t ∧
          v = Weighted.directedLPValue G w x} (Weighted.maxDirectedDensity G w) ∧
        ∀ (x : ℝ → V → V → ℝ) (s t : ℝ → V → ℝ),
          (∀ c ∈ ratios V, Weighted.DirectedLPOptimal G w c (x c) (s c) (t c)) →
            ∃ c ∈ ratios V, ∃ r ∈ range (s c) ∪ range (t c),
              Weighted.directedDensity G w (levelSet (s c) r) (levelSet (t c) r) =
                Weighted.maxDirectedDensity G w) ∧
      ((∃ S T, Weighted.IsDirectedGreedyOutput G w (ratios V) S T) ∧
        ∀ S T, Weighted.IsDirectedGreedyOutput G w (ratios V) S T →
          Weighted.maxDirectedDensity G w ≤ 2 * Weighted.directedDensity G w S T) := by
  sorry

/-! ### Disjoint sets -/

/-- The density `d'(G)`, the maximum of `d(S, T)` over the disjoint sets `S, T ⊆ V`. -/
noncomputable def maxDisjointDensity (G : Digraph V) : ℝ :=
  ⨆ p : {p : Finset V × Finset V // Disjoint p.1 p.2}, directedDensity G p.1.1 p.1.2

/-- The graph without its loops, which no pair of disjoint sets sees. -/
def withoutLoops (G : Digraph V) : Digraph V := ⟨fun i j => G.Adj i j ∧ i ≠ j⟩

/-- In a graph without loops, any two sets `S` and `T` contain disjoint sets of at least a quarter
of their density. -/
theorem exists_disjoint {G : Digraph V} (hG : ∀ i, ¬ G.Adj i i) (S T : Finset V) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, Disjoint S' T' ∧ directedDensity G S T ≤ 4 * directedDensity G S' T' := by
  sorry

/-- **Section 6** (`sec6:disjoint`). Any `α`-approximation algorithm for `d(G)` can be used to
obtain an `O(α)`-approximation for `d'(G)`: from a pair `S, T` that approximates `d` within `α` for
the graph without its loops, one gets disjoint sets that approximate `d'(G)` within `4α`.
`Charikar2000.disjoint_time` computes them in time `O(n + m)`. -/
theorem disjoint_approximation (G : Digraph V) {α : ℝ} (hα : 0 ≤ α) {S T : Finset V}
    (h : maxDirectedDensity (withoutLoops G) ≤ α * directedDensity (withoutLoops G) S T) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, Disjoint S' T' ∧
      maxDisjointDensity G ≤ 4 * α * directedDensity G S' T' := by
  sorry

end Charikar2000
