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
/-- A sum over the edges is a sum over the ordered pairs of adjacent vertices. -/
theorem sum_edge (f : V → V → ℝ) :
    ∑ e : Edge G, f e.1.1 e.1.2 = ∑ i, ∑ j, if G.Adj i j then f i j else 0 := by
  rw [← sum_product', ← sum_filter]
  exact (sum_subtype (p := fun e : V × V => G.Adj e.1 e.2) _ (fun e => by simp)
    fun e : V × V => f e.1 e.2).symm

open scoped Classical in
/-- `canonicalDirectedLP G c` is `LP(c)`, the program (11)-(16). -/
theorem canonicalDirectedLP_feasible_iff (x : V → V → ℝ) (s t : V → ℝ) :
    ((canonicalDirectedLP G c).Feasible (Sum.elim (fun e => x e.1.1 e.1.2) (Sum.elim s t)) ↔
      DirectedLPFeasible G c x s t) ∧
      (canonicalDirectedLP G c).value (Sum.elim (fun e => x e.1.1 e.1.2) (Sum.elim s t)) =
        directedLPValue G x := by
  constructor
  · rw [LinearProgram.Feasible, canonicalDirectedLP, Matrix.fromBlocks_mulVec,
      Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]
    simp only [Pi.le_def, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.zero_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Matrix.zero_apply, zero_mul,
      one_mul, sum_const_zero, zero_add, add_zero, ite_mul, neg_mul, sum_ite_eq, mem_univ,
      ite_true, Matrix.one_apply]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7⟩
      exact ⟨fun i j hij => by simpa using h1 ⟨(i, j), hij⟩,
        fun i j hij => by simpa using h2 ⟨(i, j), hij⟩, h3 (), h4 (),
        fun i j hij => h5 ⟨(i, j), hij⟩, h6, h7⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨⟨⟨fun e => by simpa using h1 _ _ e.2, fun e => by simpa using h2 _ _ e.2⟩,
        fun _ => h3, fun _ => h4⟩, fun e => h5 _ _ e.2, h6, h7⟩
  · simp only [LinearProgram.value, canonicalDirectedLP, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul, sum_const_zero, add_zero, directedLPValue]
    exact (sum_subtype _ (fun e => by simp [mem_edgesBetween]) fun e : V × V => x e.1 e.2).symm

open scoped Classical in
/-- **Section 5.1** (`sec5:dual`). The dual of `LP(c)` is the program (18)-(22): minimize
`√c γ + δ / √c` subject to `DirectedDualFeasible G α β γ δ`. -/
theorem directedDual_feasible_iff (α β : V → V → ℝ) (γ δ : ℝ) :
    ((canonicalDirectedLP G c).DualFeasible (Sum.elim (Sum.elim (fun e => α e.1.1 e.1.2)
      fun e => β e.1.1 e.1.2) (Sum.elim (fun _ => γ) fun _ => δ)) ↔
        DirectedDualFeasible G α β γ δ) ∧
      (canonicalDirectedLP G c).dualValue (Sum.elim (Sum.elim (fun e => α e.1.1 e.1.2)
        fun e => β e.1.1 e.1.2) (Sum.elim (fun _ => γ) fun _ => δ)) = directedDualValue c γ δ := by
  constructor
  · rw [LinearProgram.DualFeasible, canonicalDirectedLP, Matrix.vecMul_fromBlocks,
      Matrix.vecMul_fromBlocks, Matrix.vecMul_fromBlocks]
    simp only [Pi.le_def, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.zero_apply,
      Matrix.vecMul, dotProduct, Matrix.of_apply, Function.comp_apply, Matrix.zero_apply, mul_zero,
      sum_const_zero, add_zero, zero_add, mul_ite, mul_one, mul_neg, Fintype.sum_sum_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.one_apply, sum_ite_eq',
      mem_univ, ite_true]
    have hleft : ∀ i, (∑ e : Edge G, if e.1.1 = i then -α e.1.1 e.1.2 else 0) =
        -∑ j with G.Adj i j, α i j := fun i => by
      refine (sum_edge fun i' j' => if i' = i then -α i' j' else 0).trans ?_
      rw [sum_eq_single i (fun i' _ h => by simp [h]) (by simp)]
      simp [sum_filter, ← sum_neg_distrib, neg_ite]
    have hright : ∀ j, (∑ e : Edge G, if e.1.2 = j then -β e.1.1 e.1.2 else 0) =
        -∑ i with G.Adj i j, β i j := fun j => by
      refine (sum_edge fun i' j' => if j' = j then -β i' j' else 0).trans ?_
      rw [sum_comm, sum_eq_single j (fun j' _ h => by simp [h]) (by simp)]
      simp [sum_filter, ← sum_neg_distrib, neg_ite]
    simp only [hleft, hright]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, h7⟩
      exact ⟨fun i j hij => h1 ⟨(i, j), hij⟩, fun i => by simpa using h2 i,
        fun j => by simpa using h3 j, fun i j hij => h4 ⟨(i, j), hij⟩,
        fun i j hij => h5 ⟨(i, j), hij⟩, h6 (), h7 ()⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨⟨fun e => h1 _ _ e.2, fun i => by simpa using h2 i, fun j => by simpa using h3 j⟩,
        ⟨fun e => h4 _ _ e.2, fun e => h5 _ _ e.2⟩, fun _ => h6, fun _ => h7⟩
  · simp [LinearProgram.dualValue, canonicalDirectedLP, dotProduct, directedDualValue,
      div_eq_inv_mul]

/-- **Section 5.1** (`sec5:dual.bound`). Any feasible solution to the dual of `LP(c)` is an upper
bound on the integral solutions, the pairs `S, T` with `|S| / |T| = c`. -/
theorem directedDensity_le_directedDualValue {α β : V → V → ℝ} {γ δ : ℝ}
    (h : DirectedDualFeasible G α β γ δ) {S T : Finset V} (hc : #S / #T = c) :
    directedDensity G S T ≤ directedDualValue c γ δ := by
  classical
  subst hc
  obtain ⟨x, s, t, h', hv⟩ := lemma5 G S T
  have key := LinearProgram.value_le_dualValue
    (((canonicalDirectedLP_feasible_iff x s t).1).2 h')
    ((directedDual_feasible_iff (c := #S / #T) α β γ δ).1.2 h)
  rwa [(canonicalDirectedLP_feasible_iff x s t).2, (directedDual_feasible_iff α β γ δ).2, hv]
    at key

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
  classical
  have hnn : ∀ z i j, 0 ≤ directedAssignmentDual a z i j := fun z i j => by
    unfold directedAssignmentDual; split <;> norm_num
  refine ⟨fun i j hij => ?_, fun i => ?_, fun j => ?_, fun i j _ => hnn _ i j,
    fun i j _ => hnn _ i j, Nat.cast_nonneg _, Nat.cast_nonneg _⟩
  · have := ha i j hij
    rcases h : a i j with _ | _ | _
    · exact absurd h this
    · simp [directedAssignmentDual, h]
    · simp [directedAssignmentDual, h]
  · refine le_trans (le_of_eq ?_) (Nat.cast_le.2 (outLoad_le_maxOutLoad G a i))
    simp only [directedAssignmentDual, sum_boole, filter_filter, outLoad]
  · refine le_trans (le_of_eq ?_) (Nat.cast_le.2 (inLoad_le_maxInLoad G a j))
    simp only [directedAssignmentDual, sum_boole, filter_filter, inLoad]

/-- **Lemma 7** (`lem:7.dual`). The first proof of Lemma 7: it "follows directly from the fact that
the assignment of edges to vertices corresponds to a 0-1 solution of the dual". -/
theorem lemma7_dual {a : V → V → Option End} (ha : IsDirectedAssignment G a) {S T : Finset V}
    (hc : #S / #T = c) :
    directedDensity G S T ≤ √c * maxOutLoad G a + 1 / √c * maxInLoad G a := by
  refine (directedDensity_le_directedDualValue (directedAssignmentDual_feasible ha) hc).trans ?_
  rw [directedDualValue, div_eq_inv_mul, one_div]

end Charikar2000
