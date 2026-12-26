module

public import Charikar2000.Weighted.Defs
public import Charikar2000.Section1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Section 2: the exact algorithm for `f(G)`

The linear program (1)-(5), Lemmas 1 and 2 and Theorem 1, first for nonnegative weights and then as
the paper states them. -/

@[expose] public section

namespace Charikar2000

open Finset MeasureTheory Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
/-- The solution of the linear program in the proof of Lemma 1, for the set `S`: the variables of
the vertices of `S` and of the edges of `E(S)` are `1 / |S|`, and the others are `0`. These are the
integral solutions of Section 2. For the empty set it is the solution `0`. -/
noncomputable def setSolutionEdge (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) : ℝ :=
  if e ∈ inducedEdges G S then 1 / #S else 0

open scoped Classical in
@[inherit_doc setSolutionEdge]
noncomputable def setSolutionVertex (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 / #S else 0

namespace Weighted

variable {w x : Sym2 V → ℝ} {y : V → ℝ}

/-- Lemma 1 for a graph with weights. -/
theorem lemma1 (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) :
    LPFeasible G (setSolutionEdge G S) (setSolutionVertex S) ∧
      lpValue G w (setSolutionEdge G S) = density G w S := by
  sorry

/-- Lemma 2 for a graph with nonnegative weights. -/
theorem lemma2 (hw : IsWeight G w) (h : LPFeasible G x y) :
    ∃ r > 0, lpValue G w x ≤ density G w (levelSet y r) := by
  sorry

/-- Theorem 1 for a graph with nonnegative weights. -/
theorem theorem1 (hw : IsWeight G w) : (∃ x y, LPOptimal G w x y) ∧ ∀ x y, LPOptimal G w x y →
    lpValue G w x = maxDensity G w ∧
      (Nonempty V → ∃ i, density G w (levelSet y (y i)) = maxDensity G w) := by
  sorry

end Weighted

variable {x : Sym2 V → ℝ} {y : V → ℝ}

/-- **Lemma 1** (`lem:1`). For any `S ⊆ V`, the value of the linear program (1)-(5) is at least
`f(S)`: it has a feasible solution of value `f(S)`. -/
theorem lemma1 (G : SimpleGraph V) (S : Finset V) :
    ∃ x y, LPFeasible G x y ∧ lpValue G x = density G S := by
  sorry

/-- **Lemma 2** (`lem:2`). Given a feasible solution `(x, y)` of the linear program with value `v`,
there is a set `S`, of the form `S(r) = {i : y_i ≥ r}`, such that `f(S) ≥ v`. -/
theorem lemma2 (h : LPFeasible G x y) :
    ∃ r > 0, lpValue G x ≤ density G (levelSet y r) := by
  sorry

/-- **Section 2** (`lem:2.sets`). The sets `S(r)` are the empty set and the sets `S(y_i)` for
`i ∈ V`. -/
theorem levelSet_eq_empty_or (y : V → ℝ) (r : ℝ) :
    levelSet y r = ∅ ∨ ∃ i, levelSet y r = levelSet y (y i) := by
  sorry

/-- **Section 2** (`lem:2.levels`). To find the set of Lemma 2 it is enough to check the sets `S(r)`
obtained by setting `r = y_i` for every `i ∈ V`. -/
theorem lemma2_levels [Nonempty V] (h : LPFeasible G x y) :
    ∃ i, lpValue G x ≤ density G (levelSet y (y i)) := by
  sorry

/-- **Theorem 1** (`thm:1`). The maximum of `f(S)` is the value of the optimal solution of the
linear program (1)-(5). -/
theorem theorem1 (G : SimpleGraph V) :
    (∃ x y, LPOptimal G x y) ∧ ∀ x y, LPOptimal G x y → maxDensity G = lpValue G x := by
  sorry

/-- **Theorem 1** (`thm:1.computed`). A set `S` maximizing `f(S)` can be computed from the optimal
solution of the linear program: one of the sets `S(y_i)`, for `i ∈ V`, maximizes `f`. -/
theorem theorem1_computed [Nonempty V] (h : LPOptimal G x y) :
    ∃ i, density G (levelSet y (y i)) = maxDensity G := by
  sorry

/-- **Section 2** (`sec2:convex`). An optimal solution of the linear program is a convex combination
of integral solutions, those of the proof of Lemma 1. The sets `S` that have a positive coefficient
maximize `f(S)`. -/
theorem optimal_eq_convexCombination (h : LPOptimal G x y) :
    ∃ c : Finset V → ℝ, (∀ S, 0 ≤ c S) ∧ ∑ S, c S = 1 ∧
      (∀ e ∈ G.edgeSet, x e = ∑ S, c S * setSolutionEdge G S e) ∧
      (∀ i, y i = ∑ S, c S * setSolutionVertex S i) ∧
      ∀ S, 0 < c S → density G S = maxDensity G := by
  sorry

end Charikar2000
