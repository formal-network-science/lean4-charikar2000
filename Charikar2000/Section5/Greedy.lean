module

public import Charikar2000.Section4.Ratios

/-! # Section 5.2: the greedy approximation algorithm for `d(G)`

The assignment of each edge to one of its ends, the invariant that the greedy algorithm maintains,
Lemmas 7 to 9 and Theorem 4, first for nonnegative weights and then as the paper states them. -/

@[expose] public section

namespace Charikar2000

open Finset

variable {V : Type*} [Fintype V] {G : Digraph V} {c : ℝ}

/-- The two ends of a directed edge: the edge `ij` goes from its tail `i` to its head `j`. -/
inductive End
  | tail
  | head

/-- An assignment of directed edges to their ends: `a i j` says to which of its ends the edge `ij`
is assigned, or that it is not assigned. It is complete when each edge is assigned. -/
def IsDirectedAssignment (G : Digraph V) (a : V → V → Option End) : Prop :=
  ∀ i j, G.Adj i j → a i j ≠ none

open scoped Classical in
/-- `d_out(i)`, the number of edges `ij'` assigned to `i`. -/
noncomputable def outLoad (G : Digraph V) (a : V → V → Option End) (i : V) : ℕ :=
  #{j | G.Adj i j ∧ a i j = some .tail}

open scoped Classical in
/-- `d_in(j)`, the number of edges `i'j` assigned to `j`. -/
noncomputable def inLoad (G : Digraph V) (a : V → V → Option End) (j : V) : ℕ :=
  #{i | G.Adj i j ∧ a i j = some .head}

/-- `d_out^max`, the maximum of `d_out(i)`. -/
noncomputable def maxOutLoad (G : Digraph V) (a : V → V → Option End) : ℕ :=
  univ.sup (outLoad G a)

/-- `d_in^max`, the maximum of `d_in(j)`. -/
noncomputable def maxInLoad (G : Digraph V) (a : V → V → Option End) : ℕ := univ.sup (inLoad G a)

open scoped Classical in
/-- The assignment that the greedy algorithm constructs. `DirectedAssigns G l a` when, for the pairs
`l` produced so far, the last one first, the edges are assigned as `a` says: at first no edge is;
when `i` is removed from `S`, the edges from `i` to `T` are assigned to `i`, and when `j` is removed
from `T`, the edges from `S` to `j` are assigned to `j`. -/
inductive DirectedAssigns (G : Digraph V) :
    List (Finset V × Finset V) → (V → V → Option End) → Prop
  | start : DirectedAssigns G [(univ, univ)] fun _ _ => none
  | removeLeft {S T : Finset V} {l : List (Finset V × Finset V)} {a : V → V → Option End} {i : V}
      (before : DirectedAssigns G ((S, T) :: l) a) (mem : i ∈ S) :
      DirectedAssigns G ((S.erase i, T) :: (S, T) :: l)
        fun i' j' => if (i', j') ∈ edgesBetween G {i} T then some .tail else a i' j'
  | removeRight {S T : Finset V} {l : List (Finset V × Finset V)} {a : V → V → Option End} {j : V}
      (before : DirectedAssigns G ((S, T) :: l) a) (mem : j ∈ T) :
      DirectedAssigns G ((S, T.erase j) :: (S, T) :: l)
        fun i' j' => if (i', j') ∈ edgesBetween G S {j} then some .head else a i' j'

/-- Each execution of the greedy algorithm constructs an assignment. -/
theorem DirectedGreedyRun.exists_assigns {l : List (Finset V × Finset V)}
    (h : DirectedGreedyRun G c l) : ∃ a, DirectedAssigns G l a := by
  sorry

/-- **Section 5.2** (`sec5:invariant`). The invariant of the greedy algorithm: all edges that go
from the current set `S` to the current set `T` are unassigned, and all other edges are
assigned. -/
theorem DirectedAssigns.invariant {S T : Finset V} {l : List (Finset V × Finset V)}
    {a : V → V → Option End} (h : DirectedAssigns G ((S, T) :: l) a) {i j : V}
    (hij : G.Adj i j) : a i j = none ↔ (i, j) ∈ edgesBetween G S T := by
  sorry

/-- **Section 5.2** (`sec5:invariant.end`). At the end of the execution of the algorithm, all edges
are assigned. -/
theorem DirectedAssigns.isDirectedAssignment {l : List (Finset V × Finset V)}
    {a : V → V → Option End} (h : DirectedAssigns G l a) (hl : ∃ p ∈ l, p.1 = ∅ ∨ p.2 = ∅) :
    IsDirectedAssignment G a := by
  sorry

namespace Weighted

variable {w : V → V → ℝ}

open scoped Classical in
/-- The sum of the weights of the edges `ij'` assigned to `i`. -/
noncomputable def outLoad (G : Digraph V) (w : V → V → ℝ) (a : V → V → Option End) (i : V) : ℝ :=
  ∑ j with G.Adj i j ∧ a i j = some .tail, w i j

open scoped Classical in
/-- The sum of the weights of the edges `i'j` assigned to `j`. -/
noncomputable def inLoad (G : Digraph V) (w : V → V → ℝ) (a : V → V → Option End) (j : V) : ℝ :=
  ∑ i with G.Adj i j ∧ a i j = some .head, w i j

/-- Lemma 7 for a graph with nonnegative weights: bounds `D` and `D'` on the loads bound the
densities. -/
theorem lemma7 (hw : IsDirectedWeight G w) {a : V → V → Option End} (ha : IsDirectedAssignment G a)
    {D D' : ℝ} (hD : ∀ i, outLoad G w a i ≤ D) (hD' : ∀ j, inLoad G w a j ≤ D') {S T : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) (hc : #S / #T = c) :
    directedDensity G w S T ≤ √c * D + 1 / √c * D' := by
  sorry

/-- Lemma 7 modified to incorporate a factor `1 + ε`, as Remark 2 suggests: it is enough that `c`
approximates the ratio `|S| / |T|` within the factor `1 + ε`. -/
theorem lemma7_approx (hw : IsDirectedWeight G w) {a : V → V → Option End}
    (ha : IsDirectedAssignment G a) {D D' : ℝ} (hD : ∀ i, outLoad G w a i ≤ D)
    (hD' : ∀ j, inLoad G w a j ≤ D') {S T : Finset V} (hS : S.Nonempty) (hT : T.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hc : 0 < c) (h : c ≤ (1 + ε) * (#S / #T)) (h' : #S / #T ≤ (1 + ε) * c) :
    directedDensity G w S T ≤ (1 + ε) * (√c * D + 1 / √c * D') := by
  sorry

/-- Lemma 8 for a graph with nonnegative weights. -/
theorem lemma8 (hw : IsDirectedWeight G w) (hc : 0 < c) {l : List (Finset V × Finset V)}
    {a : V → V → Option End} (h : DirectedGreedyRun G w c l) (ha : DirectedAssigns G l a) {v : ℝ}
    (hv : ∀ p ∈ l, directedDensity G w p.1 p.2 ≤ v) :
    (∀ i, √c * outLoad G w a i ≤ v) ∧ ∀ j, 1 / √c * inLoad G w a j ≤ v := by
  sorry

/-- Lemma 9 for a graph with nonnegative weights. -/
theorem lemma9 (hw : IsDirectedWeight G w) {l : List (Finset V × Finset V)}
    {S T : Finset V} (hS : S.Nonempty) (hT : T.Nonempty)
    (h : DirectedGreedyRun G w (#S / #T) l) (hl : ∃ p ∈ l, p.1 = ∅ ∨ p.2 = ∅) {v : ℝ}
    (hv : ∀ p ∈ l, directedDensity G w p.1 p.2 ≤ v) : 1 / 2 * directedDensity G w S T ≤ v := by
  sorry

/-- The greedy algorithm terminates, for any finite and nonempty set of values of `c`, and returns
a pair of sets. -/
theorem exists_isDirectedGreedyOutput (G : Digraph V) (w : V → V → ℝ) {C : Set ℝ} (hC : C.Finite)
    (hC' : C.Nonempty) : ∃ S T, IsDirectedGreedyOutput G w C S T := by
  sorry

/-- Remark 2 for a graph with nonnegative weights. With `ε = 0` it gives Theorem 4. -/
theorem remark2 (hw : IsDirectedWeight G w) {ε : ℝ} (hε : 0 ≤ ε) {C : Set ℝ}
    (hpos : ∀ c ∈ C, 0 < c)
    (hC : ∀ q ∈ ratios V, ∃ c ∈ C, c ≤ (1 + ε) * q ∧ q ≤ (1 + ε) * c) {S T : Finset V}
    (h : IsDirectedGreedyOutput G w C S T) :
    maxDirectedDensity G w ≤ 2 * (1 + ε) * directedDensity G w S T := by
  sorry

/-- Theorem 4 for a graph with nonnegative weights. -/
theorem theorem4 (hw : IsDirectedWeight G w) {S T : Finset V}
    (h : IsDirectedGreedyOutput G w (ratios V) S T) :
    maxDirectedDensity G w ≤ 2 * directedDensity G w S T := by
  sorry

end Weighted

/-- **Lemma 7** (`lem:7`). For every assignment of the edges to their ends, the maximum of
`d(S, T)` over the pairs with `|S| / |T| = c` is at most `√c d_out^max + d_in^max / √c`. -/
theorem lemma7 {a : V → V → Option End} (ha : IsDirectedAssignment G a) {S T : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) (hc : #S / #T = c) :
    directedDensity G S T ≤ √c * maxOutLoad G a + 1 / √c * maxInLoad G a := by
  sorry

/-- **Lemma 8** (`lem:8`). Let `v` be the maximum value of `d(S, T)` for all pairs of sets `S, T`
obtained during the execution of the greedy algorithm for a particular value of `c`. Then
`√c d_out^max ≤ v` and `d_in^max / √c ≤ v`, for the assignment that the execution constructs. -/
theorem lemma8 (hc : 0 < c) {l : List (Finset V × Finset V)} {a : V → V → Option End}
    (h : DirectedGreedyRun G c l) (ha : DirectedAssigns G l a) {v : ℝ}
    (hv : IsGreatest {d | ∃ p ∈ l, d = directedDensity G p.1 p.2} v) :
    √c * maxOutLoad G a ≤ v ∧ 1 / √c * maxInLoad G a ≤ v := by
  sorry

/-- **Lemma 9** (`lem:9`). Let `v` be the maximum value of `d(S, T)` for all pairs of sets `S, T`
obtained during the execution of the greedy algorithm for a particular value of `c`. Then `v` is at
least half of the maximum of `d(S, T)` over the pairs with `|S| / |T| = c`. -/
theorem lemma9 {l : List (Finset V × Finset V)} (h : DirectedGreedyRun G c l)
    (hl : ∃ p ∈ l, p.1 = ∅ ∨ p.2 = ∅) {v : ℝ}
    (hv : IsGreatest {d | ∃ p ∈ l, d = directedDensity G p.1 p.2} v) {S T : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) (hc : #S / #T = c) :
    1 / 2 * directedDensity G S T ≤ v := by
  sorry

/-- **Section 5.2** (`sec5:ratio-differs`). The maximizing pair of Lemma 9 need not satisfy
`|S| / |T| = c`: for the graph with the vertices `0, 1` and the edge from `0` to `1`, and `c = 2`,
no pair of maximum density of a complete execution has that ratio. -/
theorem exists_greedy_ratio_ne : ∃ (G : Digraph (Fin 2)), ∃ c ∈ ratios (Fin 2),
    ∃ l, DirectedGreedyRun G c l ∧ (∃ p ∈ l, p.1 = ∅ ∨ p.2 = ∅) ∧
      ∀ p ∈ l, (∀ p' ∈ l, directedDensity G p'.1 p'.2 ≤ directedDensity G p.1 p.2) →
        (#p.1 : ℝ) / #p.2 ≠ c := by
  sorry

/-- **Theorem 4** (`thm:4`). The greedy algorithm, run for each possible value of the ratio
`|S| / |T|`, gives a 2-approximation for `d(G)`: it returns a pair of sets, and each pair that it
can return has at least half of the maximum density. -/
theorem theorem4 [Nonempty V] (G : Digraph V) :
    (∃ S T, IsDirectedGreedyOutput G (ratios V) S T) ∧
      ∀ S T, IsDirectedGreedyOutput G (ratios V) S T →
        maxDirectedDensity G ≤ 2 * directedDensity G S T := by
  sorry

/-- **Remark 2** (`rem:2`). If the greedy algorithm runs only for values of `c` that approximate
every possible ratio `|S| / |T|` within a factor `1 + ε`, such as the `O(log n / ε)` values
`guesses n ε`, this loses only a factor `1 + ε` in the approximation ratio. -/
theorem remark2 {ε : ℝ} (hε : 0 < ε) {C : Set ℝ} (hpos : ∀ c ∈ C, 0 < c)
    (hC : ∀ q ∈ ratios V, ∃ c ∈ C, c ≤ (1 + ε) * q ∧ q ≤ (1 + ε) * c) {S T : Finset V}
    (h : IsDirectedGreedyOutput G C S T) :
    maxDirectedDensity G ≤ 2 * (1 + ε) * directedDensity G S T := by
  sorry

/-- **Section 5.2** (`sec5:time.values`). The greedy algorithm has to be run for `O(log n / ε)`
values of `c` in order to get a `(2 + ε)`-approximation. -/
theorem greedy_two_add {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hV : 2 ≤ Fintype.card V) :
    ∃ C : Finset ℝ, #C ≤ 16 * (Real.log (Fintype.card V) / ε) ∧ (∀ c ∈ C, 0 < c) ∧
      ∀ G : Digraph V, (∃ S T, IsDirectedGreedyOutput G C S T) ∧
        ∀ S T, IsDirectedGreedyOutput G C S T →
          maxDirectedDensity G ≤ (2 + ε) * directedDensity G S T := by
  sorry

end Charikar2000
