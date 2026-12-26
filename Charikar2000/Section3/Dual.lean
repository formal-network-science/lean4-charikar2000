module

public import Charikar2000.Basic.LinearAlgebra.LinearProgram
public import Charikar2000.Section2.LinearProgram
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
/-- A sum over the darts of `G` is a sum over the ordered pairs of adjacent vertices. -/
theorem sum_dart (f : V → V → ℝ) :
    ∑ d : G.Dart, f d.fst d.snd = ∑ i, ∑ j, if G.Adj i j then f i j else 0 := by
  rw [← sum_product', ← sum_filter]
  refine sum_nbij (fun d => d.toProd) (fun d _ => ?_) (fun d _ d' _ h => ?_) (fun p hp => ?_)
    fun _ _ => rfl
  · simp
  · exact SimpleGraph.Dart.ext _ _ h
  · have hp : G.Adj p.1 p.2 := by simpa using hp
    exact ⟨⟨p, hp⟩, by simp, rfl⟩

open scoped Classical in
/-- `canonicalLP G` is the linear program (1)-(5). -/
theorem canonicalLP_feasible_iff (x : Sym2 V → ℝ) (y : V → ℝ) :
    ((canonicalLP G).Feasible (Sum.elim (fun e => x e) y) ↔ LPFeasible G x y) ∧
      (canonicalLP G).value (Sum.elim (fun e => x e) y) = lpValue G x := by
  have hx : ∀ d : G.Dart, ∑ e : G.edgeSet, (if d.edge = e then x e else 0) = x d.edge :=
    fun d => by
      rw [sum_eq_single ⟨d.edge, d.edge_mem⟩ (fun e _ he => by
        simp [show d.edge ≠ e from fun h => he (Subtype.ext h.symm)]) (by simp)]
      simp
  constructor
  · rw [LinearProgram.Feasible, canonicalLP, Matrix.fromBlocks_mulVec]
    simp only [Pi.le_def, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.zero_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Matrix.zero_apply,
      zero_mul, one_mul, sum_const_zero, zero_add, ite_mul, neg_mul, sum_ite_eq, mem_univ,
      ite_true, hx]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun i j hij => ⟨?_, ?_⟩, h2 (), fun i j hij => h3 ⟨_, hij⟩, h4⟩
      · simpa using h1 ⟨(i, j), hij⟩
      · simpa [Sym2.eq_swap] using h1 ⟨(j, i), hij.symm⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨fun d => ?_, fun _ => h2⟩, ⟨?_, h4⟩⟩
      · have : x d.edge ≤ y d.fst := (h1 _ _ d.adj).1
        simpa using this
      · rintro ⟨e, he⟩
        induction e with | _ i j => exact h3 i j he
  · simp only [LinearProgram.value, canonicalLP, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, one_mul, zero_mul, sum_const_zero, add_zero, lpValue]
    exact (sum_subtype _ (fun e => by simp [mem_inducedEdges]) _).symm

open scoped Classical in
/-- **Section 3.1** (`sec3:dual`). The dual of the linear program (1)-(5) is the program (7)-(10):
minimize `γ` subject to `DualFeasible G α γ`. -/
theorem dual_feasible_iff (α : V → V → ℝ) (γ : ℝ) :
    ((canonicalLP G).DualFeasible (Sum.elim (fun d => α d.fst d.snd) fun _ => γ) ↔
      DualFeasible G α γ) ∧
      (canonicalLP G).dualValue (Sum.elim (fun d => α d.fst d.snd) fun _ => γ) = γ := by
  constructor
  · rw [LinearProgram.DualFeasible, canonicalLP, Matrix.vecMul_fromBlocks]
    simp only [Pi.le_def, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.zero_apply,
      Matrix.vecMul, dotProduct, Matrix.of_apply, Function.comp_apply, Matrix.zero_apply, mul_zero,
      sum_const_zero, add_zero, mul_ite, mul_one, mul_neg]
    have hedge : ∀ i j, G.Adj i j →
        (∑ d : G.Dart, if d.edge = s(i, j) then α d.fst d.snd else 0) = α i j + α j i :=
      fun i j hij => by
        refine (sum_dart fun i' j' => if s(i', j') = s(i, j) then α i' j' else 0).trans ?_
        rw [← sum_product', ← sum_filter, ← sum_filter, filter_filter,
          show (univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2 ∧ s(p.1, p.2) = s(i, j)) =
            {(i, j), (j, i)} by
          ext ⟨i', j'⟩
          simp only [mem_filter, mem_product, mem_univ, true_and, Sym2.eq_iff, mem_insert,
            mem_singleton, Prod.mk.injEq]
          constructor
          · exact fun h => h.2
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hij, hij.symm],
          sum_pair (by simp [hij.ne])]
    have hvertex : ∀ i, (∑ d : G.Dart, if d.fst = i then -α d.fst d.snd else 0) =
        -∑ j with G.Adj i j, α i j := fun i => by
      refine (sum_dart fun i' j' => if i' = i then -α i' j' else 0).trans ?_
      rw [sum_eq_single i (fun i' _ h => by simp [h]) (by simp)]
      simp [sum_filter, ← sum_neg_distrib, neg_ite]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => h3 ⟨(i, j), hij⟩, h4 ()⟩
      · rw [← hedge i j hij]
        exact h1 ⟨s(i, j), hij⟩
      · have := h2 i
        simp only [hvertex] at this
        simpa using this
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨?_, fun i => ?_⟩, ⟨fun d => h3 _ _ d.adj, fun _ => h4⟩⟩
      · rintro ⟨e, he⟩
        induction e with | _ i j =>
        exact (h1 i j he).trans_eq (hedge i j he).symm
      · simp only [hvertex]
        simpa using h2 i
  · simp [LinearProgram.dualValue, canonicalLP, dotProduct]

open scoped Classical in
/-- The dual solution of an assignment: `α_ij = 1` if the edge `ij` is assigned to `i`, and
otherwise `α_ij = 0`. -/
noncomputable def assignmentDual (a : Sym2 V → Option V) (i j : V) : ℝ :=
  if a s(i, j) = some i then 1 else 0

/-- **Section 3.1** (`sec3:dual.assignment`). An assignment corresponds to a dual solution with
variables `α_ij, β_ij` in `{0, 1}` and `γ = d^max`, whose value is `d^max`. -/
theorem assignmentDual_feasible {a : Sym2 V → Option V} (ha : IsAssignment G a) :
    DualFeasible G (assignmentDual a) (maxLoad G a) := by
  classical
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j _ => ?_, Nat.cast_nonneg _⟩
  · obtain ⟨k, hk, hak⟩ := ha s(i, j) hij
    have h : ∀ i j, 0 ≤ assignmentDual a i j := fun i j => by
      unfold assignmentDual; split <;> norm_num
    rcases Sym2.mem_iff.1 hk with rfl | rfl
    · simpa [assignmentDual, hak] using h j k
    · simpa [assignmentDual, hak, Sym2.eq_swap (a := k)] using h i k
  · refine le_trans (le_of_eq ?_) (Nat.cast_le.2 (load_le_maxLoad G a i))
    simp only [assignmentDual, sum_boole, filter_filter]
    norm_cast
    refine card_bij (fun j _ => s(i, j)) (fun j hj => ?_) (fun j _ j' _ h => ?_) fun e he => ?_
    · simp only [mem_filter] at hj
      simp [mk_mem_inducedEdges, hj]
    · exact Sym2.congr_right.1 h
    · obtain ⟨he, hae⟩ := mem_filter.1 he
      have he := (mem_inducedEdges.1 he).1
      obtain ⟨k, hk, hak⟩ := ha e he
      obtain rfl := Option.some.inj (hae.symm.trans hak)
      obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.1 hk
      exact ⟨j, by simpa [hae] using he, rfl⟩
  · unfold assignmentDual; split <;> norm_num

/-- The value of a dual solution bounds the density. -/
theorem maxDensity_le_of_dualFeasible {α : V → V → ℝ} {γ : ℝ} (h : DualFeasible G α γ) :
    maxDensity G ≤ γ := by
  classical
  obtain ⟨S, hS⟩ := exists_density_eq_maxDensity G
  obtain ⟨x, y, h', hv⟩ := lemma1 G S
  have key := LinearProgram.value_le_dualValue (((canonicalLP_feasible_iff x y).1).2 h')
    ((dual_feasible_iff α γ).1.2 h)
  rwa [(canonicalLP_feasible_iff x y).2, (dual_feasible_iff α γ).2, hv, hS] at key

end Charikar2000
