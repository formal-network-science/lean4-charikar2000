module

public import Charikar2000.Weighted.Defs
public import Charikar2000.Section1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Section 4: the exact algorithm for `d(G)`

The linear programs `LP(c)`, Lemmas 5 and 6 and Theorem 3, first for nonnegative weights and then as
the paper states them. -/

@[expose] public section

namespace Charikar2000

open Finset MeasureTheory Set

variable {V : Type*} [Fintype V] {G : Digraph V} {c : ℝ}

open scoped Classical in
/-- The variables `x_ij` of the solution of `LP(c)` in the proof of Lemma 5, for the sets `S` and
`T`: `z` for the edges of `E(S, T)`, and `0` for the others. In the lemma,
`z = √c / |S| = 1 / (√c |T|)`. -/
noncomputable def pairSolutionEdge (G : Digraph V) (S T : Finset V) (z : ℝ) (i j : V) : ℝ :=
  if (i, j) ∈ edgesBetween G S T then z else 0

open scoped Classical in
/-- The variables `s_i` and `t_j` of the solution of `LP(c)` in the proof of Lemma 5. -/
noncomputable def pairSolutionVertex (S : Finset V) (z : ℝ) (i : V) : ℝ := if i ∈ S then z else 0

namespace Weighted

variable {w x : V → V → ℝ} {s t : V → ℝ}

/-- Lemma 5 for a graph with weights. -/
theorem lemma5 (G : Digraph V) (w : V → V → ℝ) (S T : Finset V) :
    ∃ x s t, DirectedLPFeasible G (#S / #T) x s t ∧
      directedLPValue G w x = directedDensity G w S T := by
  sorry

/-- Lemma 5 modified to incorporate a factor `1 + ε`, as Remark 1 suggests: it is enough that `c`
approximates the ratio `|S| / |T|` within the factor `1 + ε`. -/
theorem lemma5_approx (hw : IsDirectedWeight G w) {S T : Finset V} (hS : S.Nonempty)
    (hT : T.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) (h : c ≤ (1 + ε) * (#S / #T))
    (h' : #S / #T ≤ (1 + ε) * c) : ∃ x s t, DirectedLPFeasible G c x s t ∧
      directedDensity G w S T ≤ (1 + ε) * directedLPValue G w x := by
  sorry

/-- Lemma 6 for a graph with nonnegative weights. -/
theorem lemma6 (hw : IsDirectedWeight G w) (h : DirectedLPFeasible G c x s t) :
    ∃ r > 0, directedLPValue G w x ≤ directedDensity G w (levelSet s r) (levelSet t r) := by
  sorry

/-- The linear program `LP(c)` has an optimal solution. -/
theorem exists_directedLPOptimal (hw : IsDirectedWeight G w) (c : ℝ) :
    ∃ x s t, DirectedLPOptimal G w c x s t := by
  sorry

/-- The checked levels suffice: from a feasible solution of `LP(c)`, one of the pairs
`S(r), T(r)` with `r = s_i` or `r = t_j` has at least the density of its value. -/
theorem lemma6_levels [Nonempty V] (hw : IsDirectedWeight G w) (h : DirectedLPFeasible G c x s t) :
    ∃ r ∈ range s ∪ range t,
      directedLPValue G w x ≤ directedDensity G w (levelSet s r) (levelSet t r) := by
  sorry

/-- Theorem 3 for a graph with nonnegative weights. -/
theorem theorem3 [Nonempty V] (hw : IsDirectedWeight G w) {C : Set ℝ} (hC : ratios V ⊆ C) :
    IsGreatest {v | ∃ c ∈ C, ∃ x s t, DirectedLPOptimal G w c x s t ∧ v = directedLPValue G w x}
      (maxDirectedDensity G w) := by
  sorry

/-- The second part of Theorem 3 for a graph with nonnegative weights. -/
theorem theorem3_computed [Nonempty V] (hw : IsDirectedWeight G w) {C : Set ℝ}
    (hC : ratios V ⊆ C) {x : ℝ → V → V → ℝ} {s t : ℝ → V → ℝ}
    (h : ∀ c ∈ C, DirectedLPOptimal G w c (x c) (s c) (t c)) :
    ∃ c ∈ C, ∃ r ∈ range (s c) ∪ range (t c),
      directedDensity G w (levelSet (s c) r) (levelSet (t c) r) = maxDirectedDensity G w := by
  sorry

end Weighted

variable {x : V → V → ℝ} {s t : V → ℝ}

/-- **Lemma 5** (`lem:5`). Consider `S, T ⊆ V` and let `c = |S| / |T|`. Then the optimal value of
`LP(c)` is at least `d(S, T)`: it has a feasible solution of value `d(S, T)`. -/
theorem lemma5 (G : Digraph V) (S T : Finset V) :
    ∃ x s t, DirectedLPFeasible G (#S / #T) x s t ∧
      directedLPValue G x = directedDensity G S T := by
  sorry

/-- **Lemma 6** (`lem:6`). Given a feasible solution `(x, s, t)` of `LP(c)` with value `v`, there
are sets `S` and `T`, of the form `S(r) = {i : s_i ≥ r}` and `T(r) = {j : t_j ≥ r}`, such that
`d(S, T) ≥ v`. -/
theorem lemma6 (h : DirectedLPFeasible G c x s t) :
    ∃ r > 0, directedLPValue G x ≤ directedDensity G (levelSet s r) (levelSet t r) := by
  sorry

/-- **Section 4** (`lem:6.sets`). The pairs `S(r), T(r)` are the pair of empty sets and the pairs
obtained by setting `r = s_i` and `r = t_j` for `i, j ∈ V`. -/
theorem levelSet_pair_eq_empty_or (s t : V → ℝ) (r : ℝ) :
    (levelSet s r = ∅ ∧ levelSet t r = ∅) ∨
      ∃ r' ∈ range s ∪ range t, levelSet s r = levelSet s r' ∧ levelSet t r = levelSet t r' := by
  sorry

/-- **Section 4** (`lem:6.levels`). To find the sets of Lemma 6 it is enough to check the pairs
`S(r), T(r)` obtained by setting `r = s_i` and `r = t_j` for every `i, j ∈ V`. -/
theorem lemma6_levels [Nonempty V] (h : DirectedLPFeasible G c x s t) :
    ∃ r ∈ range s ∪ range t,
      directedLPValue G x ≤ directedDensity G (levelSet s r) (levelSet t r) := by
  sorry

/-- **Section 4** (`sec4:ratio-differs`). The pair of sets that the proof of Lemma 6 gives need not
satisfy `|S| / |T| = c`: for the graph with the vertices `0, 1` and the edge from `0` to `1`, and
`c = 2`, an optimal solution of `LP(c)` has no pair `S(r), T(r)` with that ratio. -/
theorem exists_levelSet_ratio_ne : ∃ (G : Digraph (Fin 2)), ∃ c ∈ ratios (Fin 2), ∃ x s t,
    DirectedLPOptimal G c x s t ∧ ∀ r, (#(levelSet s r) : ℝ) / #(levelSet t r) ≠ c := by
  sorry

/-- Each `LP(c)` has an optimal solution. -/
theorem exists_directedLPOptimal (G : Digraph V) (c : ℝ) :
    ∃ x s t, DirectedLPOptimal G c x s t := by
  sorry

/-- **Theorem 3** (`thm:3`). The maximum of `d(S, T)` is the maximum over `c` of the value of the
optimal solution to `LP(c)`. Here `c` ranges over any set `C` that contains the possible values of
the ratio `|S| / |T|`: over these values, as in the algorithm, or over all positive numbers. -/
theorem theorem3 [Nonempty V] (G : Digraph V) {C : Set ℝ} (hC : ratios V ⊆ C) :
    IsGreatest {v | ∃ c ∈ C, ∃ x s t, DirectedLPOptimal G c x s t ∧ v = directedLPValue G x}
      (maxDirectedDensity G) := by
  sorry

/-- **Theorem 3** (`thm:3.computed`). Sets `S, T` maximizing `d(S, T)` can be computed from the
optimal solutions to the linear programs `LP(c)`: one of the pairs `S(r), T(r)` of one of these
solutions, with `r = s_i` or `r = t_j`, maximizes `d`. -/
theorem theorem3_computed [Nonempty V] {C : Set ℝ} (hC : ratios V ⊆ C) {x : ℝ → V → V → ℝ}
    {s t : ℝ → V → ℝ} (h : ∀ c ∈ C, DirectedLPOptimal G c (x c) (s c) (t c)) :
    ∃ c ∈ C, ∃ r ∈ range (s c) ∪ range (t c),
      directedDensity G (levelSet (s c) r) (levelSet (t c) r) = maxDirectedDensity G := by
  sorry

end Charikar2000
