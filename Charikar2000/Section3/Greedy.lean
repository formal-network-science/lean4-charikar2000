module

public import Charikar2000.Weighted.Defs
public import Charikar2000.Section1

/-! # Section 3: the greedy 2-approximation for `f(G)`

The assignment of each edge to one of its ends, the invariant that the greedy algorithm maintains,
Lemmas 3 and 4 and Theorem 2, first for nonnegative weights and then as the paper states them. -/

@[expose] public section

namespace Charikar2000

open Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- An assignment of edges to their ends: `a e = some i` when the edge `e` is assigned to `i`, and
`a e = none` when it is not assigned. It is complete when each edge is assigned to one of its two
ends. -/
def IsAssignment (G : SimpleGraph V) (a : Sym2 V → Option V) : Prop :=
  ∀ e ∈ G.edgeSet, ∃ i ∈ e, a e = some i

open scoped Classical in
/-- `d(i)`, the number of edges assigned to `i`. -/
noncomputable def load (G : SimpleGraph V) (a : Sym2 V → Option V) (i : V) : ℕ :=
  #{e ∈ inducedEdges G univ | a e = some i}

/-- `d^max`, the maximum of `d(i)`. -/
noncomputable def maxLoad (G : SimpleGraph V) (a : Sym2 V → Option V) : ℕ := univ.sup (load G a)

open scoped Classical in
/-- The assignment that the greedy algorithm constructs. `Assigns G l a` when, for the sets `l`
constructed so far, the last one first, the edges are assigned as `a` says: at first no edge is, and
when `i` is removed from `S`, the edges from `i` to the rest of `S` are assigned to `i`. -/
inductive Assigns (G : SimpleGraph V) : List (Finset V) → (Sym2 V → Option V) → Prop
  | start : Assigns G [univ] fun _ => none
  | iteration {S : Finset V} {l : List (Finset V)} {a : Sym2 V → Option V} {i : V}
      (before : Assigns G (S :: l) a) (mem : i ∈ S) :
      Assigns G (S.erase i :: S :: l)
        fun e => if e ∈ inducedEdges G S ∧ i ∈ e then some i else a e

/-- Each execution of the greedy algorithm constructs an assignment. -/
theorem GreedyRun.exists_assigns {l : List (Finset V)} (h : GreedyRun G l) :
    ∃ a, Assigns G l a := by
  sorry

/-- **Section 3** (`sec3:invariant`). The invariant of the greedy algorithm: all edges between two
vertices in the current set `S` are unassigned, and all other edges are assigned, to one of their
ends. -/
theorem Assigns.invariant {S : Finset V} {l : List (Finset V)} {a : Sym2 V → Option V}
    (h : Assigns G (S :: l) a) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    (e ∈ inducedEdges G S → a e = none) ∧ (e ∉ inducedEdges G S → ∃ i ∈ e, a e = some i) := by
  sorry

/-- **Section 3** (`sec3:invariant.end`). At the end of the execution of the algorithm, all edges
are assigned. -/
theorem Assigns.isAssignment {l : List (Finset V)} {a : Sym2 V → Option V} (h : Assigns G l a)
    (hl : ∅ ∈ l) : IsAssignment G a := by
  sorry

namespace Weighted

variable {w : Sym2 V → ℝ}

open scoped Classical in
/-- The sum of the weights of the edges assigned to `i`. -/
noncomputable def load (G : SimpleGraph V) (w : Sym2 V → ℝ) (a : Sym2 V → Option V) (i : V) : ℝ :=
  ∑ e ∈ inducedEdges G univ with a e = some i, w e

/-- Lemma 3 for a graph with nonnegative weights: a bound `D` on the loads bounds the density. -/
theorem lemma3 (hw : IsWeight G w) {a : Sym2 V → Option V} (ha : IsAssignment G a) {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ i, load G w a i ≤ D) : maxDensity G w ≤ D := by
  sorry

/-- Lemma 4 for a graph with nonnegative weights: twice a bound `v` on the densities of the sets
that the greedy algorithm constructs bounds the loads. -/
theorem lemma4 (hw : IsWeight G w) {l : List (Finset V)} {a : Sym2 V → Option V}
    (h : GreedyRun G w l) (ha : Assigns G l a) {v : ℝ} (hv : ∀ S ∈ l, density G w S ≤ v) (i : V) :
    load G w a i ≤ 2 * v := by
  sorry

/-- The greedy algorithm terminates and returns a set. -/
theorem exists_isGreedyOutput (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ∃ S, IsGreedyOutput G w S := by
  sorry

/-- Theorem 2 for a graph with nonnegative weights. -/
theorem theorem2 (hw : IsWeight G w) {S : Finset V} (h : IsGreedyOutput G w S) :
    maxDensity G w ≤ 2 * density G w S := by
  sorry

end Weighted

/-- **Lemma 3** (`lem:3`). For every assignment of the edges to their ends, the maximum of `f(S)` is
at most `d^max`. -/
theorem lemma3 {a : Sym2 V → Option V} (ha : IsAssignment G a) : maxDensity G ≤ maxLoad G a := by
  sorry

/-- **Lemma 4** (`lem:4`). Let `v` be the maximum value of `f(S)` for all sets `S` obtained during
the execution of the greedy algorithm. Then `d^max ≤ 2v`, for the assignment that the execution
constructs. -/
theorem lemma4 {l : List (Finset V)} {a : Sym2 V → Option V} (h : GreedyRun G l)
    (ha : Assigns G l a) {v : ℝ} (hv : IsGreatest {d | ∃ S ∈ l, d = density G S} v) :
    maxLoad G a ≤ 2 * v := by
  sorry

/-- **Theorem 2** (`thm:2`). The greedy algorithm gives a 2-approximation for `f(G)`: it returns a
set, and each set that it can return has at least half of the maximum density. -/
theorem theorem2 (G : SimpleGraph V) :
    (∃ S, IsGreedyOutput G S) ∧ ∀ S, IsGreedyOutput G S → maxDensity G ≤ 2 * density G S := by
  sorry

end Charikar2000
