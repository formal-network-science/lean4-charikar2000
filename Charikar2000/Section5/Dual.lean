module

public import Charikar2000.Basic.LinearAlgebra.LinearProgram
public import Charikar2000.Section5.Greedy
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Section 5.1: the intuition behind the algorithm

The dual (18)-(22) of `LP(c)`, and the dual solution that an assignment gives.

The printed constraint (21) is `δ ≥ ∑_i α_ij`. The dual has `δ ≥ ∑_i β_ij`, as the text after it
says: `δ` is the maximum number of edges assigned to a vertex `j`. The condition `β_ij ≥ 0`, which
(22) omits, is part of the dual. -/

@[expose] public section

namespace Charikar2000

open Finset

variable {V : Type*} [Fintype V] {G : Digraph V} {c : ℝ}

open scoped Classical in
/-- The constraints (19)-(22) of the dual of `LP(c)`. -/
structure DirectedDualFeasible (G : Digraph V) (α β : V → V → ℝ) (γ δ : ℝ) : Prop where
  one_le : ∀ i j, G.Adj i j → 1 ≤ α i j + β i j
  sum_left_le : ∀ i, ∑ j with G.Adj i j, α i j ≤ γ
  sum_right_le : ∀ j, ∑ i with G.Adj i j, β i j ≤ δ
  left_nonneg : ∀ i j, G.Adj i j → 0 ≤ α i j
  right_nonneg : ∀ i j, G.Adj i j → 0 ≤ β i j
  tail_nonneg : 0 ≤ γ
  head_nonneg : 0 ≤ δ

/-- The objective (18) of the dual of `LP(c)`. -/
noncomputable def directedDualValue (c γ δ : ℝ) : ℝ := √c * γ + δ / √c

/-- The edges of a directed graph, as a type. -/
abbrev Edge (G : Digraph V) : Type _ := {e : V × V // G.Adj e.1 e.2}

open scoped Classical in
/-- `LP(c)` in canonical form. It has a variable for each edge and the variables `s_i` and `t_j`,
the constraints `x_ij - s_i ≤ 0` and `x_ij - t_j ≤ 0` for each edge `ij`, and the constraints
`∑ s_i ≤ √c` and `∑ t_j ≤ 1 / √c`. -/
noncomputable def canonicalDirectedLP (G : Digraph V) (c : ℝ) :
    LinearProgram ((Edge G ⊕ Edge G) ⊕ (Unit ⊕ Unit)) (Edge G ⊕ (V ⊕ V)) where
  A := .fromBlocks (.fromRows 1 1)
    (.fromBlocks (.of fun e i => if e.1.1 = i then -1 else 0) 0 0
      (.of fun e j => if e.1.2 = j then -1 else 0)) 0
    (.fromBlocks (.of fun _ _ => 1) 0 0 (.of fun _ _ => 1))
  b := Sum.elim (fun _ => 0) (Sum.elim (fun _ => √c) fun _ => 1 / √c)
  c := Sum.elim (fun _ => 1) fun _ => 0

open scoped Classical in
/-- `canonicalDirectedLP G c` is `LP(c)`, the program (11)-(16). -/
theorem canonicalDirectedLP_feasible_iff (x : V → V → ℝ) (s t : V → ℝ) :
    ((canonicalDirectedLP G c).Feasible (Sum.elim (fun e => x e.1.1 e.1.2) (Sum.elim s t)) ↔
      DirectedLPFeasible G c x s t) ∧
      (canonicalDirectedLP G c).value (Sum.elim (fun e => x e.1.1 e.1.2) (Sum.elim s t)) =
        directedLPValue G x := by
  sorry

open scoped Classical in
/-- **Section 5.1** (`sec5:dual`). The dual of `LP(c)` is the program (18)-(22): minimize
`√c γ + δ / √c` subject to `DirectedDualFeasible G α β γ δ`. -/
theorem directedDual_feasible_iff (α β : V → V → ℝ) (γ δ : ℝ) :
    ((canonicalDirectedLP G c).DualFeasible (Sum.elim (Sum.elim (fun e => α e.1.1 e.1.2)
      fun e => β e.1.1 e.1.2) (Sum.elim (fun _ => γ) fun _ => δ)) ↔
        DirectedDualFeasible G α β γ δ) ∧
      (canonicalDirectedLP G c).dualValue (Sum.elim (Sum.elim (fun e => α e.1.1 e.1.2)
        fun e => β e.1.1 e.1.2) (Sum.elim (fun _ => γ) fun _ => δ)) = directedDualValue c γ δ := by
  sorry

/-- **Section 5.1** (`sec5:dual.bound`). Any feasible solution to the dual of `LP(c)` is an upper
bound on the integral solutions, the pairs `S, T` with `|S| / |T| = c`. -/
theorem directedDensity_le_directedDualValue {α β : V → V → ℝ} {γ δ : ℝ}
    (h : DirectedDualFeasible G α β γ δ) {S T : Finset V} (hc : #S / #T = c) :
    directedDensity G S T ≤ directedDualValue c γ δ := by
  sorry

open scoped Classical in
/-- The dual solution of an assignment: `α_ij = 1` if the edge `ij` is assigned to its tail `i`,
`β_ij = 1` if it is assigned to its head `j`, and otherwise they are `0`. -/
noncomputable def directedAssignmentDual (a : V → V → Option End) (z : End) (i j : V) : ℝ :=
  if a i j = some z then 1 else 0

/-- **Section 5.1** (`sec5:dual.assignment`). An assignment corresponds to a dual solution with
variables `α_ij, β_ij` in `{0, 1}`, where `γ` is the maximum number of edges assigned to a vertex as
their tail and `δ` the maximum number assigned to a vertex as their head. Its value is
`√c d_out^max + d_in^max / √c`. -/
theorem directedAssignmentDual_feasible {a : V → V → Option End} (ha : IsDirectedAssignment G a) :
    DirectedDualFeasible G (directedAssignmentDual a .tail) (directedAssignmentDual a .head)
      (maxOutLoad G a) (maxInLoad G a) := by
  sorry

/-- **Lemma 7** (`lem:7.dual`). The first proof of Lemma 7: it "follows directly from the fact that
the assignment of edges to vertices corresponds to a 0-1 solution of the dual". -/
theorem lemma7_dual {a : V → V → Option End} (ha : IsDirectedAssignment G a) {S T : Finset V}
    (hc : #S / #T = c) :
    directedDensity G S T ≤ √c * maxOutLoad G a + 1 / √c * maxInLoad G a := by
  sorry

end Charikar2000
