module

public import Charikar2000.Defs

/-! # Graphs with weights on the edges

"All the algorithms presented in this paper generalize to the setting where edges have weights"
(Section 6). The definitions of the paper for a graph `G` with a weight `w e` for each edge `e`: the
numbers of edges become sums of weights. With weights `1` they are the definitions of the paper
(`density_eq_weighted` and the other bridges of this file). The arguments of Sections 2 to 5 are
carried out for nonnegative weights, and the results of the paper are the case of weights `1`. -/

@[expose] public section

namespace Charikar2000

open Finset

namespace Weighted

section Undirected

variable {V : Type*} [Fintype V]

/-- The weights of the edges are nonnegative. -/
def IsWeight (G : SimpleGraph V) (w : Sym2 V → ℝ) : Prop := ∀ e ∈ G.edgeSet, 0 ≤ w e

/-- The density `f(S)`: the sum of the weights of the edges induced by `S`, divided by `|S|`. -/
noncomputable def density (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) : ℝ :=
  (∑ e ∈ inducedEdges G S, w e) / #S

/-- The density `f(G)`, the maximum of `f(S)` over `S ⊆ V`. -/
noncomputable def maxDensity (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  ⨆ S : Finset V, density G w S

/-- The objective of the linear program: the sum of `w_ij x_ij` over the edges. -/
noncomputable def lpValue (G : SimpleGraph V) (w x : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ inducedEdges G univ, w e * x e

/-- `(x, y)` is an optimal solution of the linear program, whose constraints do not depend on the
weights. -/
structure LPOptimal (G : SimpleGraph V) (w x : Sym2 V → ℝ) (y : V → ℝ) : Prop where
  feasible : LPFeasible G x y
  le_value : ∀ x' y', LPFeasible G x' y' → lpValue G w x' ≤ lpValue G w x

open scoped Classical in
/-- The sum of the weights of the edges between `i` and the vertices of `S`. -/
noncomputable def degreeIn (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) (i : V) : ℝ :=
  ∑ j ∈ S with G.Adj i j, w s(i, j)

open scoped Classical in
/-- The executions of the greedy algorithm, as in `Charikar2000.GreedyRun`. -/
inductive GreedyRun (G : SimpleGraph V) (w : Sym2 V → ℝ) : List (Finset V) → Prop
  | start : GreedyRun G w [univ]
  | iteration {S : Finset V} {l : List (Finset V)} {i : V} (run : GreedyRun G w (S :: l))
      (mem : i ∈ S) (least : ∀ j ∈ S, degreeIn G w S i ≤ degreeIn G w S j) :
      GreedyRun G w (S.erase i :: S :: l)

/-- The greedy algorithm can return `S`. -/
def IsGreedyOutput (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) : Prop :=
  (Nonempty V → S.Nonempty) ∧
    ∃ l, GreedyRun G w l ∧ ∅ ∈ l ∧ S ∈ l ∧ ∀ S' ∈ l, density G w S' ≤ density G w S

end Undirected

section Directed

variable {V : Type*} [Fintype V]

/-- The weights of the edges are nonnegative. -/
def IsDirectedWeight (G : Digraph V) (w : V → V → ℝ) : Prop := ∀ i j, G.Adj i j → 0 ≤ w i j

/-- The sum of the weights of the edges that go from `S` to `T`. -/
noncomputable def weightBetween (G : Digraph V) (w : V → V → ℝ) (S T : Finset V) : ℝ :=
  ∑ e ∈ edgesBetween G S T, w e.1 e.2

/-- The density `d(S, T)`: the sum of the weights of the edges from `S` to `T`, over `√(|S||T|)`. -/
noncomputable def directedDensity (G : Digraph V) (w : V → V → ℝ) (S T : Finset V) : ℝ :=
  weightBetween G w S T / √(#S * #T)

/-- The density `d(G)`, the maximum of `d(S, T)` over `S, T ⊆ V`. -/
noncomputable def maxDirectedDensity (G : Digraph V) (w : V → V → ℝ) : ℝ :=
  ⨆ p : Finset V × Finset V, directedDensity G w p.1 p.2

/-- The objective of `LP(c)`: the sum of `w_ij x_ij` over the edges. -/
noncomputable def directedLPValue (G : Digraph V) (w x : V → V → ℝ) : ℝ :=
  ∑ e ∈ edgesBetween G univ univ, w e.1 e.2 * x e.1 e.2

/-- `(x, s, t)` is an optimal solution of `LP(c)`, whose constraints do not depend on the
weights. -/
structure DirectedLPOptimal (G : Digraph V) (w : V → V → ℝ) (c : ℝ) (x : V → V → ℝ)
    (s t : V → ℝ) : Prop where
  feasible : DirectedLPFeasible G c x s t
  le_value : ∀ x' s' t', DirectedLPFeasible G c x' s' t' →
    directedLPValue G w x' ≤ directedLPValue G w x

open scoped Classical in
/-- The executions of the greedy algorithm for the value `c`, as in
`Charikar2000.DirectedGreedyRun`. -/
inductive DirectedGreedyRun (G : Digraph V) (w : V → V → ℝ) (c : ℝ) :
    List (Finset V × Finset V) → Prop
  | start : DirectedGreedyRun G w c [(univ, univ)]
  | removeLeft {S T : Finset V} {l : List (Finset V × Finset V)} {i j : V}
      (run : DirectedGreedyRun G w c ((S, T) :: l)) (memS : i ∈ S) (memT : j ∈ T)
      (leastS : ∀ i' ∈ S, weightBetween G w {i} T ≤ weightBetween G w {i'} T)
      (leastT : ∀ j' ∈ T, weightBetween G w S {j} ≤ weightBetween G w S {j'})
      (le : √c * weightBetween G w {i} T ≤ 1 / √c * weightBetween G w S {j}) :
      DirectedGreedyRun G w c ((S.erase i, T) :: (S, T) :: l)
  | removeRight {S T : Finset V} {l : List (Finset V × Finset V)} {i j : V}
      (run : DirectedGreedyRun G w c ((S, T) :: l)) (memS : i ∈ S) (memT : j ∈ T)
      (leastS : ∀ i' ∈ S, weightBetween G w {i} T ≤ weightBetween G w {i'} T)
      (leastT : ∀ j' ∈ T, weightBetween G w S {j} ≤ weightBetween G w S {j'})
      (lt : 1 / √c * weightBetween G w S {j} < √c * weightBetween G w {i} T) :
      DirectedGreedyRun G w c ((S, T.erase j) :: (S, T) :: l)

/-- The greedy algorithm, run for each value `c` of the set `C`, can return the pair `(S, T)`. -/
def IsDirectedGreedyOutput (G : Digraph V) (w : V → V → ℝ) (C : Set ℝ) (S T : Finset V) : Prop :=
  (Nonempty V → S.Nonempty ∧ T.Nonempty) ∧
    ∃ l : ℝ → List (Finset V × Finset V),
      (∀ c ∈ C, DirectedGreedyRun G w c (l c) ∧ ∃ p ∈ l c, p.1 = ∅ ∨ p.2 = ∅) ∧
      (∃ c ∈ C, (S, T) ∈ l c) ∧
      ∀ c ∈ C, ∀ p ∈ l c, directedDensity G w p.1 p.2 ≤ directedDensity G w S T

end Directed

end Weighted

/-! ### The weights `1` -/

section Bridges

variable {V : Type*} [Fintype V]

theorem density_eq_weighted (G : SimpleGraph V) : density G = Weighted.density G fun _ => 1 := by
  ext S; simp [density, Weighted.density]

theorem maxDensity_eq_weighted (G : SimpleGraph V) :
    maxDensity G = Weighted.maxDensity G fun _ => 1 := by
  simp [maxDensity, Weighted.maxDensity, density_eq_weighted]

theorem lpValue_eq_weighted (G : SimpleGraph V) : lpValue G = Weighted.lpValue G fun _ => 1 := by
  ext x; simp [lpValue, Weighted.lpValue]

theorem lpOptimal_iff_weighted {G : SimpleGraph V} {x : Sym2 V → ℝ} {y : V → ℝ} :
    LPOptimal G x y ↔ Weighted.LPOptimal G (fun _ => 1) x y := by
  constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨h, ?_⟩ <;> simpa [lpValue_eq_weighted] using h'

omit [Fintype V] in
theorem degreeIn_eq_weighted (G : SimpleGraph V) (S : Finset V) (i : V) :
    (degreeIn G S i : ℝ) = Weighted.degreeIn G (fun _ => 1) S i := by
  simp [degreeIn, Weighted.degreeIn]

theorem greedyRun_iff_weighted {G : SimpleGraph V} {l : List (Finset V)} :
    GreedyRun G l ↔ Weighted.GreedyRun G (fun _ => 1) l := by
  constructor <;> intro h
  · induction h with
    | start => exact .start
    | iteration _ mem least ih =>
      exact .iteration ih mem fun j hj => by
        simpa [← degreeIn_eq_weighted] using least j hj
  · induction h with
    | start => exact .start
    | iteration _ mem least ih =>
      exact .iteration ih mem fun j hj => by
        simpa [← degreeIn_eq_weighted] using least j hj

theorem isGreedyOutput_iff_weighted {G : SimpleGraph V} {S : Finset V} :
    IsGreedyOutput G S ↔ Weighted.IsGreedyOutput G (fun _ => 1) S := by
  simp [IsGreedyOutput, Weighted.IsGreedyOutput, greedyRun_iff_weighted, density_eq_weighted]

theorem card_edgesBetween_eq_weighted (G : Digraph V) (S T : Finset V) :
    (#(edgesBetween G S T) : ℝ) = Weighted.weightBetween G (fun _ _ => 1) S T := by
  simp [Weighted.weightBetween]

theorem directedDensity_eq_weighted (G : Digraph V) :
    directedDensity G = Weighted.directedDensity G fun _ _ => 1 := by
  ext S T; simp [directedDensity, Weighted.directedDensity, card_edgesBetween_eq_weighted]

theorem maxDirectedDensity_eq_weighted (G : Digraph V) :
    maxDirectedDensity G = Weighted.maxDirectedDensity G fun _ _ => 1 := by
  simp [maxDirectedDensity, Weighted.maxDirectedDensity, directedDensity_eq_weighted]

theorem directedLPValue_eq_weighted (G : Digraph V) :
    directedLPValue G = Weighted.directedLPValue G fun _ _ => 1 := by
  ext x; simp [directedLPValue, Weighted.directedLPValue]

theorem directedLPOptimal_iff_weighted {G : Digraph V} {c : ℝ} {x : V → V → ℝ} {s t : V → ℝ} :
    DirectedLPOptimal G c x s t ↔ Weighted.DirectedLPOptimal G (fun _ _ => 1) c x s t := by
  constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨h, ?_⟩ <;>
    simpa [directedLPValue_eq_weighted] using h'

theorem directedGreedyRun_iff_weighted {G : Digraph V} {c : ℝ}
    {l : List (Finset V × Finset V)} :
    DirectedGreedyRun G c l ↔ Weighted.DirectedGreedyRun G (fun _ _ => 1) c l := by
  have key : ∀ S T S' T' : Finset V, #(edgesBetween G S T) ≤ #(edgesBetween G S' T') ↔
      Weighted.weightBetween G (fun _ _ => 1) S T ≤
        Weighted.weightBetween G (fun _ _ => 1) S' T' := by
    simp [← card_edgesBetween_eq_weighted]
  constructor <;> intro h
  · induction h with
    | start => exact .start
    | removeLeft _ hi hj hS hT hle ih =>
      simp only [key, card_edgesBetween_eq_weighted] at hS hT hle
      exact .removeLeft ih hi hj hS hT hle
    | removeRight _ hi hj hS hT hlt ih =>
      simp only [key, card_edgesBetween_eq_weighted] at hS hT hlt
      exact .removeRight ih hi hj hS hT hlt
  · induction h with
    | start => exact .start
    | removeLeft _ hi hj hS hT hle ih =>
      simp only [← card_edgesBetween_eq_weighted, Nat.cast_le] at hS hT hle
      exact .removeLeft ih hi hj hS hT hle
    | removeRight _ hi hj hS hT hlt ih =>
      simp only [← card_edgesBetween_eq_weighted, Nat.cast_le] at hS hT hlt
      exact .removeRight ih hi hj hS hT hlt

theorem isDirectedGreedyOutput_iff_weighted {G : Digraph V} {C : Set ℝ} {S T : Finset V} :
    IsDirectedGreedyOutput G C S T ↔
      Weighted.IsDirectedGreedyOutput G (fun _ _ => 1) C S T := by
  simp [IsDirectedGreedyOutput, Weighted.IsDirectedGreedyOutput, directedGreedyRun_iff_weighted,
    directedDensity_eq_weighted]

end Bridges

/-! ### Weights in the memory -/

/-- The memory holds the graph `G` with the weights `w`: the weight of the edge number `k` is the
entry `k` of the array `w`. -/
structure Memory.HoldsWeightedGraph {n : ℕ} (s : Memory) (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℝ) : Prop extends s.HoldsGraph G where
  weight : ∀ i j, G.Adj i j → ∀ k < s.nat "m",
    s(s.natArray "u" k, s.natArray "v" k) = s(i.val, j.val) → s.realArray "w" k = w s(i, j)

/-- The memory holds the directed graph `G` with the weights `w`. -/
structure Memory.HoldsWeightedDigraph {n : ℕ} (s : Memory) (G : Digraph (Fin n))
    (w : Fin n → Fin n → ℝ) : Prop extends s.HoldsDigraph G where
  weight : ∀ i j, G.Adj i j → ∀ k < s.nat "m",
    s.natArray "u" k = i → s.natArray "v" k = j → s.realArray "w" k = w i j

end Charikar2000
