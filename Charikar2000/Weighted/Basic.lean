module

public import Charikar2000.Weighted.Defs
public import Mathlib.Data.Fintype.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Graphs with weights on the edges: basic facts -/

@[expose] public section

namespace Charikar2000

open Finset

variable {V : Type*} [Fintype V]

theorem mem_inducedEdges {G : SimpleGraph V} {S : Finset V} {e : Sym2 V} :
    e ∈ inducedEdges G S ↔ e ∈ G.edgeSet ∧ ∀ i ∈ e, i ∈ S := by
  simp [inducedEdges]

theorem mk_mem_inducedEdges {G : SimpleGraph V} {S : Finset V} {i j : V} :
    s(i, j) ∈ inducedEdges G S ↔ G.Adj i j ∧ i ∈ S ∧ j ∈ S := by
  simp [mem_inducedEdges]

theorem mem_edgesBetween {G : Digraph V} {S T : Finset V} {e : V × V} :
    e ∈ edgesBetween G S T ↔ G.Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∈ T := by
  simp [edgesBetween]

@[simp]
theorem inducedEdges_empty (G : SimpleGraph V) : inducedEdges G ∅ = ∅ := by
  ext e
  induction e with | _ i j => simp [mk_mem_inducedEdges]

@[simp]
theorem edgesBetween_empty_left (G : Digraph V) (T : Finset V) : edgesBetween G ∅ T = ∅ := by
  ext e; simp [mem_edgesBetween]

@[simp]
theorem edgesBetween_empty_right (G : Digraph V) (S : Finset V) : edgesBetween G S ∅ = ∅ := by
  ext e; simp [mem_edgesBetween]

theorem mem_levelSet {y : V → ℝ} {r : ℝ} {i : V} : i ∈ levelSet y r ↔ r ≤ y i := by
  simp [levelSet]

namespace Weighted

section Undirected

variable {G : SimpleGraph V} {w : Sym2 V → ℝ}

omit [Fintype V] in
theorem isWeight_one (G : SimpleGraph V) : IsWeight G fun _ => 1 := fun _ _ => zero_le_one

@[simp]
theorem density_empty (G : SimpleGraph V) (w : Sym2 V → ℝ) : density G w ∅ = 0 := by
  simp [density]

theorem sum_nonneg_of_isWeight (hw : IsWeight G w) (S : Finset V) :
    0 ≤ ∑ e ∈ inducedEdges G S, w e :=
  sum_nonneg fun e he => hw e (mem_inducedEdges.1 he).1

theorem density_nonneg (hw : IsWeight G w) (S : Finset V) : 0 ≤ density G w S :=
  div_nonneg (sum_nonneg_of_isWeight hw S) (Nat.cast_nonneg _)

/-- The sum of the weights is `f(S) |S|`, for the empty set too. -/
theorem density_mul_card (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) :
    density G w S * #S = ∑ e ∈ inducedEdges G S, w e := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · exact div_mul_cancel₀ _ (by simpa using hS.ne_empty)

/-- The maximum in the definition of `f(G)` is attained. -/
theorem exists_density_eq_maxDensity (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ∃ S, density G w S = maxDensity G w :=
  exists_eq_ciSup_of_finite

theorem density_le_maxDensity (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) :
    density G w S ≤ maxDensity G w :=
  le_ciSup (Set.finite_range _).bddAbove S

theorem maxDensity_nonneg (G : SimpleGraph V) (w : Sym2 V → ℝ) : 0 ≤ maxDensity G w := by
  simpa using density_le_maxDensity G w ∅

/-- The degrees in the subgraph induced by `S` add up to twice the weight of its edges. -/
theorem sum_degreeIn (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) :
    ∑ i ∈ S, degreeIn G w S i = 2 * ∑ e ∈ inducedEdges G S, w e := by
  classical
  have h : ∑ i ∈ S, degreeIn G w S i =
      ∑ p ∈ (S ×ˢ S).filter fun p => G.Adj p.1 p.2, w s(p.1, p.2) := by
    simp only [degreeIn, sum_filter, sum_product]
  rw [h, ← sum_fiberwise_of_maps_to (t := inducedEdges G S) (g := fun p => s(p.1, p.2))
    (fun p hp => by simp only [mem_filter, mem_product] at hp; simp [mk_mem_inducedEdges, hp]),
    mul_sum]
  refine sum_congr rfl fun e he => ?_
  induction e with | _ a b =>
  obtain ⟨hab, ha, hb⟩ := mk_mem_inducedEdges.1 he
  rw [show (((S ×ˢ S).filter fun p => G.Adj p.1 p.2).filter fun p => s(p.1, p.2) = s(a, b)) =
      {(a, b), (b, a)} by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, Sym2.eq_iff, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · exact fun h => h.2
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [ha, hb, hab, hab.symm]]
  rw [sum_pair (by simp [hab.ne]), Sym2.eq_swap (a := b)]
  ring

end Undirected

section Directed

variable {G : Digraph V} {w : V → V → ℝ}

omit [Fintype V] in
theorem isDirectedWeight_one (G : Digraph V) : IsDirectedWeight G fun _ _ => 1 :=
  fun _ _ _ => zero_le_one

@[simp]
theorem weightBetween_empty_left (G : Digraph V) (w : V → V → ℝ) (T : Finset V) :
    weightBetween G w ∅ T = 0 := by simp [weightBetween]

@[simp]
theorem weightBetween_empty_right (G : Digraph V) (w : V → V → ℝ) (S : Finset V) :
    weightBetween G w S ∅ = 0 := by simp [weightBetween]

theorem weightBetween_nonneg (hw : IsDirectedWeight G w) (S T : Finset V) :
    0 ≤ weightBetween G w S T :=
  sum_nonneg fun _ he => hw _ _ (mem_edgesBetween.1 he).1

open scoped Classical in
theorem weightBetween_eq (G : Digraph V) (w : V → V → ℝ) (S T : Finset V) :
    weightBetween G w S T = ∑ i ∈ S, ∑ j ∈ T, if G.Adj i j then w i j else 0 := by
  rw [← sum_product', ← sum_filter]
  refine sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
  simp [mem_edgesBetween, and_comm]

theorem weightBetween_eq_sum_left (G : Digraph V) (w : V → V → ℝ) (S T : Finset V) :
    weightBetween G w S T = ∑ i ∈ S, weightBetween G w {i} T := by
  classical simp [weightBetween_eq]

theorem weightBetween_eq_sum_right (G : Digraph V) (w : V → V → ℝ) (S T : Finset V) :
    weightBetween G w S T = ∑ j ∈ T, weightBetween G w S {j} := by
  classical simp only [weightBetween_eq, sum_singleton]; exact sum_comm

theorem directedDensity_nonneg (hw : IsDirectedWeight G w) (S T : Finset V) :
    0 ≤ directedDensity G w S T :=
  div_nonneg (weightBetween_nonneg hw S T) (Real.sqrt_nonneg _)

@[simp]
theorem directedDensity_empty_left (G : Digraph V) (w : V → V → ℝ) (T : Finset V) :
    directedDensity G w ∅ T = 0 := by simp [directedDensity]

@[simp]
theorem directedDensity_empty_right (G : Digraph V) (w : V → V → ℝ) (S : Finset V) :
    directedDensity G w S ∅ = 0 := by simp [directedDensity]

/-- The weight between `S` and `T` is `d(S, T) √(|S||T|)`, for empty sets too. -/
theorem directedDensity_mul_sqrt (G : Digraph V) (w : V → V → ℝ) (S T : Finset V) :
    directedDensity G w S T * √(#S * #T) = weightBetween G w S T := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have := hS.card_pos
  have := hT.card_pos
  exact div_mul_cancel₀ _ (by positivity)

/-- The maximum in the definition of `d(G)` is attained. -/
theorem exists_directedDensity_eq_maxDirectedDensity (G : Digraph V) (w : V → V → ℝ) :
    ∃ S T, directedDensity G w S T = maxDirectedDensity G w := by
  obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite
    (f := fun p : Finset V × Finset V => directedDensity G w p.1 p.2)
  exact ⟨p.1, p.2, hp⟩

theorem directedDensity_le_maxDirectedDensity (G : Digraph V) (w : V → V → ℝ) (S T : Finset V) :
    directedDensity G w S T ≤ maxDirectedDensity G w :=
  le_ciSup (f := fun p : Finset V × Finset V => directedDensity G w p.1 p.2)
    (Set.finite_range _).bddAbove (S, T)

theorem maxDirectedDensity_nonneg (G : Digraph V) (w : V → V → ℝ) :
    0 ≤ maxDirectedDensity G w := by
  simpa using directedDensity_le_maxDirectedDensity G w ∅ ∅

end Directed

end Weighted

end Charikar2000
