module

public import Charikar2000.Defs

/-! # Section 1.1: definitions and notation

The remarks of the paper on its two notions of density. -/

@[expose] public section

namespace Charikar2000

open Finset

section Undirected

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)

/-- The maximum in the definition of `f(G)` is attained. -/
theorem exists_density_eq_maxDensity : ∃ S, density G S = maxDensity G := by
  sorry

theorem density_le_maxDensity : density G S ≤ maxDensity G := by
  sorry

/-- **Section 1.1** (`sec1:average-degree`). `2 f(S)` is the average degree of the subgraph induced
by `S`. -/
theorem two_mul_density : 2 * density G S = (∑ i ∈ S, (degreeIn G S i : ℝ)) / #S := by
  sorry

/-- **Section 1.1** (`sec1:average-degree.max`). `2 f(G)` is the maximum average degree over all
induced subgraphs. -/
theorem two_mul_maxDensity [Nonempty V] :
    IsGreatest {a | ∃ S : Finset V, S.Nonempty ∧ a = (∑ i ∈ S, (degreeIn G S i : ℝ)) / #S}
      (2 * maxDensity G) := by
  sorry

end Undirected

section Directed

variable {V : Type*} [Fintype V] (G : Digraph V) (S T : Finset V)

/-- The maximum in the definition of `d(G)` is attained. -/
theorem exists_directedDensity_eq_maxDirectedDensity :
    ∃ S T, directedDensity G S T = maxDirectedDensity G := by
  sorry

theorem directedDensity_le_maxDirectedDensity :
    directedDensity G S T ≤ maxDirectedDensity G := by
  sorry

/-- **Section 1.1** (`sec1:average-edges`). For `|S| = |T|`, the density `d(S, T)` is the average
number of edges going from a vertex in `S` to `T`, and also the average number of edges going into a
vertex in `T` from `S`. -/
theorem directedDensity_of_card_eq (h : #S = #T) :
    directedDensity G S T = (∑ i ∈ S, (#(edgesBetween G {i} T) : ℝ)) / #S ∧
      directedDensity G S T = (∑ j ∈ T, (#(edgesBetween G S {j}) : ℝ)) / #T := by
  sorry

end Directed

end Charikar2000
