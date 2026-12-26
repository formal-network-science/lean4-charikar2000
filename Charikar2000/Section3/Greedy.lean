module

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

/-- **Section 3** (`sec3:invariant`). The invariant of the greedy algorithm: all edges between two
vertices in the current set `S` are unassigned, and all other edges are assigned, to one of their
ends. -/
theorem Assigns.invariant {S : Finset V} {l : List (Finset V)} {a : Sym2 V → Option V}
    (h : Assigns G (S :: l) a) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    (e ∈ inducedEdges G S → a e = none) ∧ (e ∉ inducedEdges G S → ∃ i ∈ e, a e = some i) := by
  classical
  generalize hl : S :: l = L at h
  induction h generalizing S l with
  | start =>
    obtain ⟨rfl, -⟩ := List.cons.inj hl
    exact ⟨fun _ => rfl, fun h => absurd (mem_inducedEdges.2 ⟨he, fun _ _ => mem_univ _⟩) h⟩
  | @iteration S' l' a i before mem ih =>
    obtain ⟨rfl, -⟩ := List.cons.inj hl
    obtain ⟨h1, h2⟩ := ih rfl
    have key : e ∈ inducedEdges G (S'.erase i) ↔ e ∈ inducedEdges G S' ∧ i ∉ e := by
      simp only [mem_inducedEdges, mem_erase]
      grind
    rw [key]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa [h.2] using h1 h.1
    · by_cases h' : e ∈ inducedEdges G S'
      · have hi : i ∈ e := by tauto
        exact ⟨i, hi, by simp [h', hi]⟩
      · simpa [h'] using h2 h'

/-- The sets that the algorithm constructs before the current one are not empty. -/
theorem Assigns.empty_notMem {S : Finset V} {l : List (Finset V)} {a : Sym2 V → Option V}
    (h : Assigns G (S :: l) a) : ∅ ∉ l := by
  generalize hl : S :: l = L at h
  induction h generalizing S l with
  | start => simp [(List.cons.inj hl).2]
  | iteration before mem ih =>
    obtain ⟨-, rfl⟩ := List.cons.inj hl
    simpa [ih rfl] using (ne_empty_of_mem mem).symm

theorem Assigns.ne_nil {l : List (Finset V)} {a : Sym2 V → Option V} (h : Assigns G l a) :
    l ≠ [] := by
  cases h <;> simp

/-- An edge is only assigned to a vertex that the algorithm has removed. -/
theorem Assigns.notMem_of_eq_some {S : Finset V} {l : List (Finset V)} {a : Sym2 V → Option V}
    (h : Assigns G (S :: l) a) {e : Sym2 V} {j : V} (hj : a e = some j) : j ∉ S := by
  classical
  generalize hl : S :: l = L at h
  induction h generalizing S l with
  | start => simp at hj
  | iteration before mem ih =>
    obtain ⟨rfl, -⟩ := List.cons.inj hl
    dsimp only at hj
    split_ifs at hj with he
    · simp [Option.some.inj hj]
    · exact fun h => ih hj rfl (mem_of_mem_erase h)

/-- **Section 3** (`sec3:invariant.end`). At the end of the execution of the algorithm, all edges
are assigned. -/
theorem Assigns.isAssignment {l : List (Finset V)} {a : Sym2 V → Option V} (h : Assigns G l a)
    (hl : ∅ ∈ l) : IsAssignment G a := by
  obtain ⟨S, l', rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil
  obtain rfl | h0 := List.mem_cons.1 hl
  · exact fun e he => (h.invariant e he).2 (by simp)
  · exact absurd h0 h.empty_notMem

namespace Weighted

variable {w : Sym2 V → ℝ}

open scoped Classical in
/-- The sum of the weights of the edges assigned to `i`. -/
noncomputable def load (G : SimpleGraph V) (w : Sym2 V → ℝ) (a : Sym2 V → Option V) (i : V) : ℝ :=
  ∑ e ∈ inducedEdges G univ with a e = some i, w e

/-- **Lemma 3** (`lem:3`) for a graph with nonnegative weights: a bound `D` on the loads bounds the
density. -/
theorem lemma3 (hw : IsWeight G w) {a : Sym2 V → Option V} (ha : IsAssignment G a) {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ i, load G w a i ≤ D) : maxDensity G w ≤ D := by
  classical
  obtain ⟨S, hS⟩ := exists_density_eq_maxDensity G w
  rw [← hS]
  -- Each edge of `E(S)` is assigned to a vertex of `S`.
  have hsub : inducedEdges G S ⊆ S.biUnion fun i => {e ∈ inducedEdges G univ | a e = some i} := by
    intro e he
    obtain ⟨he', hmem⟩ := mem_inducedEdges.1 he
    obtain ⟨i, hi, hai⟩ := ha e he'
    exact mem_biUnion.2 ⟨i, hmem i hi, mem_filter.2
      ⟨mem_inducedEdges.2 ⟨he', fun _ _ => mem_univ _⟩, hai⟩⟩
  have hle : ∑ e ∈ inducedEdges G S, w e ≤ #S * D :=
    calc ∑ e ∈ inducedEdges G S, w e
        ≤ ∑ e ∈ S.biUnion fun i => {e ∈ inducedEdges G univ | a e = some i}, w e := by
          refine sum_le_sum_of_subset_of_nonneg hsub fun e he _ => ?_
          obtain ⟨i, -, he⟩ := mem_biUnion.1 he
          exact hw e (mem_inducedEdges.1 (mem_filter.1 he).1).1
      _ = ∑ i ∈ S, load G w a i := by
          refine sum_biUnion fun i _ j _ hij => disjoint_left.2 fun e he he' => hij ?_
          exact Option.some.inj ((mem_filter.1 he).2.symm.trans (mem_filter.1 he').2)
      _ ≤ #S * D := by simpa using sum_le_card_nsmul S _ D fun i _ => h i
  exact div_le_of_le_mul₀ (Nat.cast_nonneg _) hD (by rwa [mul_comm])

/-- The degree of a vertex of minimum degree in the subgraph induced by `S` is at most `2 f(S)`. -/
theorem degreeIn_le {S : Finset V} {i : V} (hi : i ∈ S)
    (least : ∀ j ∈ S, degreeIn G w S i ≤ degreeIn G w S j) :
    degreeIn G w S i ≤ 2 * density G w S := by
  have h1 : #S * degreeIn G w S i ≤ ∑ j ∈ S, degreeIn G w S j := by
    simpa using card_nsmul_le_sum S _ _ least
  have h2 : (0 : ℝ) < #S := by exact_mod_cast card_pos.2 ⟨i, hi⟩
  rw [sum_degreeIn, ← density_mul_card] at h1
  nlinarith

open scoped Classical in
/-- A vertex gets edges assigned to it only at the point when it is removed from `S`: then its load
is its degree in the subgraph induced by `S`, and the other loads do not change. -/
theorem load_iteration {S : Finset V} {l : List (Finset V)} {a : Sym2 V → Option V} {i : V}
    (h : Assigns G (S :: l) a) (hi : i ∈ S) (j : V) :
    load G w (fun e => if e ∈ inducedEdges G S ∧ i ∈ e then some i else a e) j =
      if j = i then degreeIn G w S i else load G w a j := by
  split_ifs with hj
  · subst hj
    symm
    refine sum_bij (fun k _ => s(j, k)) (fun k hk => ?_) (fun k _ k' _ hkk => ?_) (fun e he => ?_)
      fun _ _ => rfl
    · simp only [mem_filter] at hk
      simp [mk_mem_inducedEdges, hk, hi]
    · exact Sym2.congr_right.1 hkk
    · obtain ⟨he, hae⟩ := mem_filter.1 he
      have : e ∈ inducedEdges G S ∧ j ∈ e := by
        by_contra hne
        simp only [hne, ite_false] at hae
        exact h.notMem_of_eq_some hae hi
      obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.1 this.2
      have := mk_mem_inducedEdges.1 this.1
      exact ⟨k, by simp [this], rfl⟩
  · refine sum_congr (filter_congr fun e he => ?_) fun _ _ => rfl
    dsimp only
    split_ifs with h'
    · simp [(h.invariant e (mem_inducedEdges.1 he).1).1 h'.1, Ne.symm hj]
    · rfl

/-- Each execution of the greedy algorithm constructs an assignment. -/
theorem GreedyRun.exists_assigns {l : List (Finset V)} (h : GreedyRun G w l) :
    ∃ a, Assigns G l a := by
  induction h with
  | start => exact ⟨_, .start⟩
  | iteration _ mem _ ih => exact ⟨_, .iteration ih.choose_spec mem⟩

open scoped Classical in
/-- The last iteration of an execution. -/
theorem GreedyRun.of_cons_cons {S S' : Finset V} {l : List (Finset V)}
    (h : GreedyRun G w (S' :: S :: l)) : GreedyRun G w (S :: l) ∧
      ∃ i ∈ S, (∀ j ∈ S, degreeIn G w S i ≤ degreeIn G w S j) ∧ S.erase i = S' := by
  generalize hl : S' :: S :: l = L at h
  cases h with
  | start => simp at hl
  | iteration run mem least =>
    obtain ⟨h', hl⟩ := List.cons.inj hl
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    exact ⟨run, _, mem, least, h'.symm⟩

/-- The greedy algorithm terminates: from the current set `S` it gets to the empty set. -/
theorem GreedyRun.exists_empty_mem {S : Finset V} {l : List (Finset V)}
    (h : GreedyRun G w (S :: l)) : ∃ l', GreedyRun G w l' ∧ ∅ ∈ l' := by
  classical
  induction hn : #S generalizing S l with
  | zero => exact ⟨_, h, by simp [card_eq_zero.1 hn]⟩
  | succ n ih =>
    obtain ⟨i, hi, least⟩ := exists_min_image S (degreeIn G w S) (card_pos.1 (by omega))
    exact ih (.iteration h hi least) (by rw [card_erase_of_mem hi, hn, Nat.add_sub_cancel])

theorem GreedyRun.univ_mem {l : List (Finset V)} (h : GreedyRun G w l) : univ ∈ l := by
  induction h with
  | start => simp
  | iteration _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- The greedy algorithm returns a set. -/
theorem exists_isGreedyOutput (hw : IsWeight G w) : ∃ S, IsGreedyOutput G w S := by
  classical
  obtain ⟨l, hl, h0⟩ := GreedyRun.exists_empty_mem (.start (G := G) (w := w))
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, fun h => (not_isEmpty_iff.2 h hV).elim, l, hl, h0, h0, fun S' _ => by
      rw [Subsingleton.elim S' ∅]⟩
  · obtain ⟨S, hS, hmax⟩ := exists_max_image (l.toFinset.filter (·.Nonempty)) (density G w)
      ⟨univ, mem_filter.2 ⟨List.mem_toFinset.2 hl.univ_mem, univ_nonempty⟩⟩
    simp only [mem_filter, List.mem_toFinset] at hS hmax
    refine ⟨S, fun _ => hS.2, l, hl, h0, hS.1, fun S' hS' => ?_⟩
    rcases S'.eq_empty_or_nonempty with rfl | h
    · simpa using density_nonneg hw S
    · exact hmax S' ⟨hS', h⟩

/-- **Lemma 4** (`lem:4`) for a graph with nonnegative weights: twice a bound `v` on the densities
of the sets that the greedy algorithm constructs bounds the loads. -/
theorem lemma4 (hw : IsWeight G w) {l : List (Finset V)} {a : Sym2 V → Option V}
    (h : GreedyRun G w l) (ha : Assigns G l a) {v : ℝ} (hv : ∀ S ∈ l, density G w S ≤ v) (i : V) :
    load G w a i ≤ 2 * v := by
  classical
  have hv0 : 0 ≤ v := by
    obtain ⟨S, l', rfl⟩ := List.exists_cons_of_ne_nil ha.ne_nil
    exact (density_nonneg hw S).trans (hv S (by simp))
  induction ha with
  | start => simpa [load] using hv0
  | iteration before mem ih =>
    obtain ⟨run, k, mem', least, hk⟩ := h.of_cons_cons
    obtain rfl := erase_injOn _ mem' mem hk
    rw [load_iteration before mem]
    split_ifs with h'
    · exact (degreeIn_le mem least).trans (by
        linarith [hv _ (List.mem_cons_of_mem _ List.mem_cons_self)])
    · exact ih run fun S hS => hv S (List.mem_cons_of_mem _ hS)

/-- **Theorem 2** (`thm:2`) for a graph with nonnegative weights. -/
theorem theorem2 (hw : IsWeight G w) {S : Finset V} (h : IsGreedyOutput G w S) :
    maxDensity G w ≤ 2 * density G w S := by
  obtain ⟨-, l, hl, h0, -, hmax⟩ := h
  obtain ⟨a, ha⟩ := hl.exists_assigns
  exact lemma3 hw (ha.isAssignment h0) (mul_nonneg zero_le_two (density_nonneg hw S))
    (lemma4 hw hl ha hmax)

end Weighted

/-- Each execution of the greedy algorithm constructs an assignment. -/
theorem GreedyRun.exists_assigns {l : List (Finset V)} (h : GreedyRun G l) :
    ∃ a, Assigns G l a :=
  Weighted.GreedyRun.exists_assigns (greedyRun_iff_weighted.1 h)

theorem load_eq_weighted (G : SimpleGraph V) (a : Sym2 V → Option V) (i : V) :
    (load G a i : ℝ) = Weighted.load G (fun _ => 1) a i := by
  simp [load, Weighted.load]

theorem load_le_maxLoad (G : SimpleGraph V) (a : Sym2 V → Option V) (i : V) :
    load G a i ≤ maxLoad G a :=
  le_sup (f := load G a) (mem_univ i)

/-- **Lemma 3** (`lem:3`). For every assignment of the edges to their ends, the maximum of `f(S)` is
at most `d^max`. -/
theorem lemma3 {a : Sym2 V → Option V} (ha : IsAssignment G a) : maxDensity G ≤ maxLoad G a := by
  rw [maxDensity_eq_weighted]
  exact Weighted.lemma3 (Weighted.isWeight_one G) ha (Nat.cast_nonneg _) fun i => by
    rw [← load_eq_weighted]
    exact_mod_cast load_le_maxLoad G a i

/-- **Lemma 4** (`lem:4`). Let `v` be the maximum value of `f(S)` for all sets `S` obtained during
the execution of the greedy algorithm. Then `d^max ≤ 2v`, for the assignment that the execution
constructs. -/
theorem lemma4 {l : List (Finset V)} {a : Sym2 V → Option V} (h : GreedyRun G l)
    (ha : Assigns G l a) {v : ℝ} (hv : IsGreatest {d | ∃ S ∈ l, d = density G S} v) :
    maxLoad G a ≤ 2 * v := by
  have key := Weighted.lemma4 (Weighted.isWeight_one G) (greedyRun_iff_weighted.1 h) ha
    fun S hS => by simpa [density_eq_weighted] using hv.2 ⟨S, hS, rfl⟩
  simp only [← load_eq_weighted] at key
  obtain ⟨S, hS, hv'⟩ := hv.1
  rcases isEmpty_or_nonempty V with hV | hV
  · have : 0 ≤ density G S := by unfold density; positivity
    simpa [maxLoad, hv'] using this
  · obtain ⟨i, -, hi⟩ := exists_mem_eq_sup univ univ_nonempty (load G a)
    simpa [maxLoad, hi] using key i

/-- **Theorem 2** (`thm:2`). The greedy algorithm gives a 2-approximation for `f(G)`: it returns a
set, and each set that it can return has at least half of the maximum density. -/
theorem theorem2 (G : SimpleGraph V) :
    (∃ S, IsGreedyOutput G S) ∧ ∀ S, IsGreedyOutput G S → maxDensity G ≤ 2 * density G S := by
  simp only [isGreedyOutput_iff_weighted, maxDensity_eq_weighted, density_eq_weighted]
  exact ⟨Weighted.exists_isGreedyOutput (Weighted.isWeight_one G),
    fun S => Weighted.theorem2 (Weighted.isWeight_one G)⟩

end Charikar2000
