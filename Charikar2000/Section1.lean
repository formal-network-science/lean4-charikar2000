module

public import Charikar2000.Weighted.Basic

/-! # Section 1.1: definitions and notation

The remarks of the paper on its two notions of density. -/

@[expose] public section

namespace Charikar2000

open Finset

section Undirected

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)

/-- The maximum in the definition of `f(G)` is attained. -/
theorem exists_density_eq_maxDensity : ∃ S, density G S = maxDensity G := by
  simpa [density_eq_weighted, maxDensity_eq_weighted] using
    Weighted.exists_density_eq_maxDensity G fun _ => 1

theorem density_le_maxDensity : density G S ≤ maxDensity G := by
  simpa [density_eq_weighted, maxDensity_eq_weighted] using
    Weighted.density_le_maxDensity G (fun _ => 1) S

/-- **Section 1.1** (`sec1:average-degree`). `2 f(S)` is the average degree of the subgraph induced
by `S`. -/
theorem two_mul_density : 2 * density G S = (∑ i ∈ S, (degreeIn G S i : ℝ)) / #S := by
  rw [density, ← mul_div_assoc]
  simp [degreeIn_eq_weighted, Weighted.sum_degreeIn]

/-- **Section 1.1** (`sec1:average-degree.max`). `2 f(G)` is the maximum average degree over all
induced subgraphs. -/
theorem two_mul_maxDensity [Nonempty V] :
    IsGreatest {a | ∃ S : Finset V, S.Nonempty ∧ a = (∑ i ∈ S, (degreeIn G S i : ℝ)) / #S}
      (2 * maxDensity G) := by
  constructor
  · obtain ⟨S, hS⟩ := exists_density_eq_maxDensity G
    rcases S.eq_empty_or_nonempty with rfl | h
    · refine ⟨univ, univ_nonempty, ?_⟩
      rw [← two_mul_density]
      have h0 : maxDensity G = 0 := by simp [← hS, density]
      have h1 : 0 ≤ density G univ := by unfold density; positivity
      linarith [density_le_maxDensity G univ]
    · exact ⟨S, h, by rw [← two_mul_density, hS]⟩
  · rintro _ ⟨S, -, rfl⟩
    rw [← two_mul_density]
    linarith [density_le_maxDensity G S]

end Undirected

section Directed

variable {V : Type*} [Fintype V] (G : Digraph V) (S T : Finset V)

/-- The maximum in the definition of `d(G)` is attained. -/
theorem exists_directedDensity_eq_maxDirectedDensity :
    ∃ S T, directedDensity G S T = maxDirectedDensity G := by
  simpa [directedDensity_eq_weighted, maxDirectedDensity_eq_weighted] using
    Weighted.exists_directedDensity_eq_maxDirectedDensity G fun _ _ => 1

theorem directedDensity_le_maxDirectedDensity :
    directedDensity G S T ≤ maxDirectedDensity G := by
  simpa [directedDensity_eq_weighted, maxDirectedDensity_eq_weighted] using
    Weighted.directedDensity_le_maxDirectedDensity G (fun _ _ => 1) S T

/-- **Section 1.1** (`sec1:average-edges`). For `|S| = |T|`, the density `d(S, T)` is the average
number of edges going from a vertex in `S` to `T`, and also the average number of edges going into a
vertex in `T` from `S`. -/
theorem directedDensity_of_card_eq (h : #S = #T) :
    directedDensity G S T = (∑ i ∈ S, (#(edgesBetween G {i} T) : ℝ)) / #S ∧
      directedDensity G S T = (∑ j ∈ T, (#(edgesBetween G S {j}) : ℝ)) / #T := by
  have hs : directedDensity G S T = Weighted.weightBetween G (fun _ _ => 1) S T / #S := by
    rw [directedDensity, ← h, Real.sqrt_mul_self (Nat.cast_nonneg _), card_edgesBetween_eq_weighted]
  simp only [hs, card_edgesBetween_eq_weighted, ← Weighted.weightBetween_eq_sum_left,
    ← Weighted.weightBetween_eq_sum_right, ← h, and_self]

end Directed

end Charikar2000
