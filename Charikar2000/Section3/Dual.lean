module

public import Charikar2000.Basic.LinearAlgebra.LinearProgram
public import Charikar2000.Section3.Greedy
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Data.Matrix.Block

/-! # Section 3.1: the intuition behind the upper bound

The dual (7)-(10) of the linear program (1)-(5), and the dual solution that an assignment gives.

The paper writes `α_ij` for the variable of the edge `ij` at its end `i`, and `β_ij` for the
variable of the same edge at its end `j`. Here `α i j` is the variable of the edge between `i` and
`j` at its end `i`, so that `β_ij` is `α j i`, whichever of its ends an edge is written with first.
The sum in (9) is over the edges at `i`. The condition `β_ij ≥ 0`, which (10) omits, is part of the
dual. -/

@[expose] public section

namespace Charikar2000

open Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
/-- The constraints (8)-(10) of the dual program. -/
structure DualFeasible (G : SimpleGraph V) (α : V → V → ℝ) (γ : ℝ) : Prop where
  one_le : ∀ i j, G.Adj i j → 1 ≤ α i j + α j i
  sum_le : ∀ i, ∑ j with G.Adj i j, α i j ≤ γ
  edge_nonneg : ∀ i j, G.Adj i j → 0 ≤ α i j
  nonneg : 0 ≤ γ

open scoped Classical in
/-- The linear program (1)-(5) in canonical form. It has a variable for each edge and one for each
vertex, a constraint `x_ij - y_i ≤ 0` for each edge `ij` and each of its ends `i`, and the
constraint `∑ y_i ≤ 1`. -/
noncomputable def canonicalLP (G : SimpleGraph V) :
    LinearProgram (G.Dart ⊕ Unit) (G.edgeSet ⊕ V) where
  A := .fromBlocks (.of fun d e => if d.edge = e then 1 else 0)
    (.of fun d i => if d.fst = i then -1 else 0) 0 (.of fun _ _ => 1)
  b := Sum.elim (fun _ => 0) fun _ => 1
  c := Sum.elim (fun _ => 1) fun _ => 0

open scoped Classical in
/-- `canonicalLP G` is the linear program (1)-(5). -/
theorem canonicalLP_feasible_iff (x : Sym2 V → ℝ) (y : V → ℝ) :
    ((canonicalLP G).Feasible (Sum.elim (fun e => x e) y) ↔ LPFeasible G x y) ∧
      (canonicalLP G).value (Sum.elim (fun e => x e) y) = lpValue G x := by
  sorry

open scoped Classical in
/-- **Section 3.1** (`sec3:dual`). The dual of the linear program (1)-(5) is the program (7)-(10):
minimize `γ` subject to `DualFeasible G α γ`. -/
theorem dual_feasible_iff (α : V → V → ℝ) (γ : ℝ) :
    ((canonicalLP G).DualFeasible (Sum.elim (fun d => α d.fst d.snd) fun _ => γ) ↔
      DualFeasible G α γ) ∧
      (canonicalLP G).dualValue (Sum.elim (fun d => α d.fst d.snd) fun _ => γ) = γ := by
  sorry

open scoped Classical in
/-- The dual solution of an assignment: `α_ij = 1` if the edge `ij` is assigned to `i`, and
otherwise `α_ij = 0`. -/
noncomputable def assignmentDual (a : Sym2 V → Option V) (i j : V) : ℝ :=
  if a s(i, j) = some i then 1 else 0

/-- **Section 3.1** (`sec3:dual.assignment`). An assignment corresponds to a dual solution with
variables `α_ij, β_ij` in `{0, 1}` and `γ = d^max`, whose value is `d^max`. -/
theorem assignmentDual_feasible {a : Sym2 V → Option V} (ha : IsAssignment G a) :
    DualFeasible G (assignmentDual a) (maxLoad G a) := by
  sorry

/-- The value of a dual solution bounds the density. -/
theorem maxDensity_le_of_dualFeasible {α : V → V → ℝ} {γ : ℝ} (h : DualFeasible G α γ) :
    maxDensity G ≤ γ := by
  sorry

end Charikar2000
