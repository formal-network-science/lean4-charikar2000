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

/-- **Section 5.2** (`sec5:invariant`). The invariant of the greedy algorithm: all edges that go
from the current set `S` to the current set `T` are unassigned, and all other edges are
assigned. -/
theorem DirectedAssigns.invariant {S T : Finset V} {l : List (Finset V × Finset V)}
    {a : V → V → Option End} (h : DirectedAssigns G ((S, T) :: l) a) {i j : V}
    (hij : G.Adj i j) : a i j = none ↔ (i, j) ∈ edgesBetween G S T := by
  classical
  generalize hl : (S, T) :: l = L at h
  induction h generalizing S T l with
  | start =>
    obtain ⟨⟨rfl, rfl⟩, -⟩ := (List.cons.inj hl).imp_left Prod.mk.inj
    simp [mem_edgesBetween, hij]
  | @removeLeft S' T' l' a k before mem ih =>
    obtain ⟨⟨rfl, rfl⟩, -⟩ := (List.cons.inj hl).imp_left Prod.mk.inj
    have := ih rfl
    simp only [mem_edgesBetween, hij, true_and, mem_singleton, mem_erase] at this ⊢
    split_ifs with h' <;> grind
  | @removeRight S' T' l' a k before mem ih =>
    obtain ⟨⟨rfl, rfl⟩, -⟩ := (List.cons.inj hl).imp_left Prod.mk.inj
    have := ih rfl
    simp only [mem_edgesBetween, hij, true_and, mem_singleton, mem_erase] at this ⊢
    split_ifs with h' <;> grind

/-- The sets only lose vertices. -/
theorem DirectedAssigns.subset {S T : Finset V} {l : List (Finset V × Finset V)}
    {a : V → V → Option End} (h : DirectedAssigns G ((S, T) :: l) a) :
    ∀ p ∈ (S, T) :: l, S ⊆ p.1 ∧ T ⊆ p.2 := by
  classical
  generalize hl : (S, T) :: l = L at h
  induction h generalizing S T l with
  | start =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := (List.cons.inj hl).imp_left Prod.mk.inj
    simp
  | removeLeft before mem ih =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := (List.cons.inj hl).imp_left Prod.mk.inj
    intro p hp
    obtain rfl | hp := List.mem_cons.1 hp
    · exact ⟨subset_rfl, subset_rfl⟩
    · exact ⟨(erase_subset _ _).trans (ih rfl p hp).1, (ih rfl p hp).2⟩
  | removeRight before mem ih =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := (List.cons.inj hl).imp_left Prod.mk.inj
    intro p hp
    obtain rfl | hp := List.mem_cons.1 hp
    · exact ⟨subset_rfl, subset_rfl⟩
    · exact ⟨(ih rfl p hp).1, (erase_subset _ _).trans (ih rfl p hp).2⟩

theorem DirectedAssigns.ne_nil {l : List (Finset V × Finset V)} {a : V → V → Option End}
    (h : DirectedAssigns G l a) : l ≠ [] := by
  cases h <;> simp

/-- An edge is only assigned to a vertex that the algorithm has removed. -/
theorem DirectedAssigns.notMem_of_eq_some {S T : Finset V} {l : List (Finset V × Finset V)}
    {a : V → V → Option End} (h : DirectedAssigns G ((S, T) :: l) a) {i j : V} :
    (a i j = some .tail → i ∉ S) ∧ (a i j = some .head → j ∉ T) := by
  classical
  generalize hl : (S, T) :: l = L at h
  induction h generalizing S T l with
  | start => simp
  | removeLeft before mem ih =>
    obtain ⟨⟨rfl, rfl⟩, -⟩ := (List.cons.inj hl).imp_left Prod.mk.inj
    have := ih rfl
    simp only [mem_edgesBetween, mem_singleton, mem_erase]
    split_ifs with h' <;> grind
  | removeRight before mem ih =>
    obtain ⟨⟨rfl, rfl⟩, -⟩ := (List.cons.inj hl).imp_left Prod.mk.inj
    have := ih rfl
    simp only [mem_edgesBetween, mem_singleton, mem_erase]
    split_ifs with h' <;> grind

/-- **Section 5.2** (`sec5:invariant.end`). At the end of the execution of the algorithm, all edges
are assigned. -/
theorem DirectedAssigns.isDirectedAssignment {l : List (Finset V × Finset V)}
    {a : V → V → Option End} (h : DirectedAssigns G l a) (hl : ∃ p ∈ l, p.1 = ∅ ∨ p.2 = ∅) :
    IsDirectedAssignment G a := by
  obtain ⟨⟨S, T⟩, l', rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil
  obtain ⟨p, hp, hp'⟩ := hl
  obtain ⟨h1, h2⟩ := h.subset p hp
  intro i j hij hnone
  have := mem_edgesBetween.1 ((h.invariant hij).1 hnone)
  rcases hp' with h0 | h0
  · exact notMem_empty _ (h0 ▸ h1 this.2.1)
  · exact notMem_empty _ (h0 ▸ h2 this.2.2)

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

open scoped Classical in
/-- Each edge from `S` to `T` is assigned to a vertex in `S` or a vertex in `T`. -/
theorem weightBetween_le (hw : IsDirectedWeight G w) {a : V → V → Option End}
    (ha : IsDirectedAssignment G a) {D D' : ℝ} (hD : ∀ i, outLoad G w a i ≤ D)
    (hD' : ∀ j, inLoad G w a j ≤ D') (S T : Finset V) :
    weightBetween G w S T ≤ #S * D + #T * D' := by
  have hsplit : ∀ i j, (if G.Adj i j then w i j else 0) =
      (if G.Adj i j ∧ a i j = some .tail then w i j else 0) +
        if G.Adj i j ∧ a i j = some .head then w i j else 0 := by
    intro i j
    by_cases hij : G.Adj i j
    · have := ha i j hij
      rcases h : a i j with _ | _ | _
      · exact absurd h this
      · simp [hij]
      · simp [hij]
    · simp [hij]
  have hnn : ∀ i j z, 0 ≤ if G.Adj i j ∧ a i j = some z then w i j else 0 := by
    intro i j z
    split_ifs with h
    exacts [hw i j h.1, le_rfl]
  rw [weightBetween_eq]
  simp only [hsplit, sum_add_distrib]
  refine add_le_add ?_ ?_
  · calc ∑ i ∈ S, ∑ j ∈ T, (if G.Adj i j ∧ a i j = some .tail then w i j else 0)
        ≤ ∑ i ∈ S, outLoad G w a i := sum_le_sum fun i _ => by
          refine (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun j _ _ => hnn i j _).trans ?_
          exact (sum_filter _ _).symm.le
      _ ≤ #S * D := by simpa using sum_le_card_nsmul S _ D fun i _ => hD i
  · rw [sum_comm]
    calc ∑ j ∈ T, ∑ i ∈ S, (if G.Adj i j ∧ a i j = some .head then w i j else 0)
        ≤ ∑ j ∈ T, inLoad G w a j := sum_le_sum fun j _ => by
          refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => hnn i j _).trans ?_
          exact (sum_filter _ _).symm.le
      _ ≤ #T * D' := by simpa using sum_le_card_nsmul T _ D' fun j _ => hD' j

theorem outLoad_nonneg (hw : IsDirectedWeight G w) (a : V → V → Option End) (i : V) :
    0 ≤ outLoad G w a i :=
  sum_nonneg fun j hj => hw i j (by
    classical exact (mem_filter.1 hj).2.1)

theorem inLoad_nonneg (hw : IsDirectedWeight G w) (a : V → V → Option End) (j : V) :
    0 ≤ inLoad G w a j :=
  sum_nonneg fun i hi => hw i j (by
    classical exact (mem_filter.1 hi).2.1)

/-- **Lemma 7** (`lem:7`) for a graph with nonnegative weights: bounds `D` and `D'` on the loads
bound the densities. -/
theorem lemma7 (hw : IsDirectedWeight G w) {a : V → V → Option End} (ha : IsDirectedAssignment G a)
    {D D' : ℝ} (hD : ∀ i, outLoad G w a i ≤ D) (hD' : ∀ j, inLoad G w a j ≤ D') {S T : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) (hc : #S / #T = c) :
    directedDensity G w S T ≤ √c * D + 1 / √c * D' := by
  have key : ∀ {p q W : ℝ}, 0 < p → 0 < q → W ≤ p * p * D + q * q * D' →
      W / (p * q) ≤ p / q * D + 1 / (p / q) * D' := fun hp hq h => by
    rw [div_le_iff₀ (mul_pos hp hq)]
    refine h.trans (le_of_eq ?_)
    field_simp
  rw [← hc, directedDensity, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
  refine key (Real.sqrt_pos.2 (by exact_mod_cast hS.card_pos))
    (Real.sqrt_pos.2 (by exact_mod_cast hT.card_pos)) ?_
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _), Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact weightBetween_le hw ha hD hD' S T

/-- **Remark 2** (`rem:2.lemma7`). Lemma 7 modified to incorporate a factor `1 + ε`: it is enough
that `c` approximates the ratio `|S| / |T|` within the factor `1 + ε`. -/
theorem lemma7_approx (hw : IsDirectedWeight G w) {a : V → V → Option End}
    (ha : IsDirectedAssignment G a) {D D' : ℝ} (hD : ∀ i, outLoad G w a i ≤ D)
    (hD' : ∀ j, inLoad G w a j ≤ D') {S T : Finset V} (hS : S.Nonempty) (hT : T.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hc : 0 < c) (h : c ≤ (1 + ε) * (#S / #T)) (h' : #S / #T ≤ (1 + ε) * c) :
    directedDensity G w S T ≤ (1 + ε) * (√c * D + 1 / √c * D') := by
  have hD0 : 0 ≤ D := (outLoad_nonneg hw a hS.choose).trans (hD _)
  have hD0' : 0 ≤ D' := (inLoad_nonneg hw a hT.choose).trans (hD' _)
  have hq : (0 : ℝ) < #S / #T :=
    div_pos (by exact_mod_cast hS.card_pos) (by exact_mod_cast hT.card_pos)
  have hε1 : √(1 + ε) ≤ 1 + ε := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hc' := Real.sqrt_pos.2 hc
  have hq' := Real.sqrt_pos.2 hq
  have h1 : √(#S / #T : ℝ) ≤ (1 + ε) * √c :=
    calc √(#S / #T : ℝ) ≤ √((1 + ε) * c) := Real.sqrt_le_sqrt h'
      _ = √(1 + ε) * √c := Real.sqrt_mul (by linarith) c
      _ ≤ _ := by gcongr
  have h2 : 1 / √(#S / #T : ℝ) ≤ (1 + ε) * (1 / √c) := by
    rw [mul_one_div, div_le_div_iff₀ hq' hc', one_mul]
    calc √c ≤ √((1 + ε) * (#S / #T)) := Real.sqrt_le_sqrt h
      _ = √(1 + ε) * √(#S / #T : ℝ) := Real.sqrt_mul (by linarith) _
      _ ≤ _ := by gcongr
  calc directedDensity G w S T ≤ √(#S / #T : ℝ) * D + 1 / √(#S / #T : ℝ) * D' :=
        lemma7 hw ha hD hD' hS hT rfl
    _ ≤ (1 + ε) * √c * D + (1 + ε) * (1 / √c) * D' := by gcongr
    _ = _ := by ring

/-- Each execution of the greedy algorithm constructs an assignment. -/
theorem DirectedGreedyRun.exists_assigns {l : List (Finset V × Finset V)}
    (h : DirectedGreedyRun G w c l) : ∃ a, DirectedAssigns G l a := by
  induction h with
  | start => exact ⟨_, .start⟩
  | removeLeft _ memS _ _ _ _ ih => exact ⟨_, .removeLeft ih.choose_spec memS⟩
  | removeRight _ _ memT _ _ _ ih => exact ⟨_, .removeRight ih.choose_spec memT⟩

/-- When `i` and `j` are vertices of minimum degree in `S` and in `T`,
`√(d_S d_T) ≤ |E(S, T)| / √(|S||T|)`. -/
theorem sqrt_mul_le_directedDensity (hw : IsDirectedWeight G w) {S T : Finset V} {i j : V}
    (memS : i ∈ S) (memT : j ∈ T)
    (leastS : ∀ i' ∈ S, weightBetween G w {i} T ≤ weightBetween G w {i'} T)
    (leastT : ∀ j' ∈ T, weightBetween G w S {j} ≤ weightBetween G w S {j'}) :
    √(weightBetween G w {i} T * weightBetween G w S {j}) ≤ directedDensity G w S T := by
  have hS : (0 : ℝ) < #S := by exact_mod_cast card_pos.2 ⟨i, memS⟩
  have hT : (0 : ℝ) < #T := by exact_mod_cast card_pos.2 ⟨j, memT⟩
  have h1 : weightBetween G w {i} T ≤ weightBetween G w S T / #S := by
    rw [le_div_iff₀' hS, weightBetween_eq_sum_left G w S T]
    simpa using card_nsmul_le_sum S _ _ leastS
  have h2 : weightBetween G w S {j} ≤ weightBetween G w S T / #T := by
    rw [le_div_iff₀' hT, weightBetween_eq_sum_right G w S T]
    simpa using card_nsmul_le_sum T _ _ leastT
  have h0 := weightBetween_nonneg hw S T
  calc √(weightBetween G w {i} T * weightBetween G w S {j})
      ≤ √(weightBetween G w S T / #S * (weightBetween G w S T / #T)) :=
        Real.sqrt_le_sqrt (mul_le_mul h1 h2 (weightBetween_nonneg hw _ _) (by positivity))
    _ = directedDensity G w S T := by
        rw [div_mul_div_comm, Real.sqrt_div (by positivity), Real.sqrt_mul_self h0,
          directedDensity]

/-- `min (√c d_S, d_T / √c) ≤ √(d_S d_T)`. -/
theorem min_le_sqrt_mul (hc : 0 < c) {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    min (√c * d) (1 / √c * d') ≤ √(d * d') := by
  have hc' := Real.sqrt_pos.2 hc
  have h1 : 0 ≤ √c * d := by positivity
  have h2 : 0 ≤ 1 / √c * d' := by positivity
  refine Real.le_sqrt_of_sq_le ?_
  calc min (√c * d) (1 / √c * d') ^ 2 = min (√c * d) (1 / √c * d') * min (√c * d) (1 / √c * d') :=
        sq _
    _ ≤ √c * d * (1 / √c * d') :=
        mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min h1 h2) h1
    _ = d * d' := by field_simp

open scoped Classical in
/-- The last iteration of an execution. -/
theorem DirectedGreedyRun.of_cons_cons {S T : Finset V} {p : Finset V × Finset V}
    {l : List (Finset V × Finset V)} (h : DirectedGreedyRun G w c (p :: (S, T) :: l)) :
    DirectedGreedyRun G w c ((S, T) :: l) ∧ ∃ i ∈ S, ∃ j ∈ T,
      (∀ i' ∈ S, weightBetween G w {i} T ≤ weightBetween G w {i'} T) ∧
      (∀ j' ∈ T, weightBetween G w S {j} ≤ weightBetween G w S {j'}) ∧
      (√c * weightBetween G w {i} T ≤ 1 / √c * weightBetween G w S {j} ∧ p = (S.erase i, T) ∨
        1 / √c * weightBetween G w S {j} < √c * weightBetween G w {i} T ∧ p = (S, T.erase j)) := by
  generalize hl : p :: (S, T) :: l = L at h
  cases h with
  | start => simp at hl
  | removeLeft run memS memT leastS leastT le =>
    obtain ⟨h', hl⟩ := List.cons.inj hl
    obtain ⟨h'', rfl⟩ := List.cons.inj hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h''
    exact ⟨run, _, memS, _, memT, leastS, leastT, .inl ⟨le, h'⟩⟩
  | removeRight run memS memT leastS leastT lt =>
    obtain ⟨h', hl⟩ := List.cons.inj hl
    obtain ⟨h'', rfl⟩ := List.cons.inj hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h''
    exact ⟨run, _, memS, _, memT, leastS, leastT, .inr ⟨lt, h'⟩⟩

open scoped Classical in
/-- A vertex gets edges assigned to it only when it is removed. When `i` is removed from `S`, its
load is the weight of its edges to `T`. -/
theorem outLoad_removeLeft {S T : Finset V} {l : List (Finset V × Finset V)}
    {a : V → V → Option End} {i : V} (h : DirectedAssigns G ((S, T) :: l) a) (hi : i ∈ S) (i' : V) :
    outLoad G w (fun i' j' => if (i', j') ∈ edgesBetween G {i} T then some .tail else a i' j') i' =
      if i' = i then weightBetween G w {i} T else outLoad G w a i' := by
  split_ifs with h'
  · subst h'
    rw [weightBetween_eq, sum_singleton, ← sum_filter, outLoad]
    refine sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
    have := (h.notMem_of_eq_some (i := i') (j := j)).1
    simp only [mem_filter, mem_univ, true_and, mem_edgesBetween, mem_singleton]
    grind
  · unfold outLoad
    simp [mem_edgesBetween, h']

open scoped Classical in
theorem inLoad_removeLeft {S T : Finset V} {l : List (Finset V × Finset V)}
    {a : V → V → Option End} {i : V} (h : DirectedAssigns G ((S, T) :: l) a) (hi : i ∈ S) (j : V) :
    inLoad G w (fun i' j' => if (i', j') ∈ edgesBetween G {i} T then some .tail else a i' j') j =
      inLoad G w a j := by
  unfold inLoad
  refine sum_congr (filter_congr fun i' _ => and_congr_right fun hij => ?_) fun _ _ => rfl
  have := h.invariant hij
  simp only [mem_edgesBetween, mem_singleton] at this ⊢
  grind

open scoped Classical in
/-- When `j` is removed from `T`, its load is the weight of its edges from `S`. -/
theorem inLoad_removeRight {S T : Finset V} {l : List (Finset V × Finset V)}
    {a : V → V → Option End} {j : V} (h : DirectedAssigns G ((S, T) :: l) a) (hj : j ∈ T) (j' : V) :
    inLoad G w (fun i' j' => if (i', j') ∈ edgesBetween G S {j} then some .head else a i' j') j' =
      if j' = j then weightBetween G w S {j} else inLoad G w a j' := by
  split_ifs with h'
  · subst h'
    rw [weightBetween_eq, sum_comm, sum_singleton, ← sum_filter, inLoad]
    refine sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
    have := (h.notMem_of_eq_some (i := i) (j := j')).2
    simp only [mem_filter, mem_univ, true_and, mem_edgesBetween, mem_singleton]
    grind
  · unfold inLoad
    simp [mem_edgesBetween, h']

open scoped Classical in
theorem outLoad_removeRight {S T : Finset V} {l : List (Finset V × Finset V)}
    {a : V → V → Option End} {j : V} (h : DirectedAssigns G ((S, T) :: l) a) (hj : j ∈ T) (i : V) :
    outLoad G w (fun i' j' => if (i', j') ∈ edgesBetween G S {j} then some .head else a i' j') i =
      outLoad G w a i := by
  unfold outLoad
  refine sum_congr (filter_congr fun j' _ => and_congr_right fun hij => ?_) fun _ _ => rfl
  have := h.invariant hij
  simp only [mem_edgesBetween, mem_singleton] at this ⊢
  grind

/-- **Lemma 8** (`lem:8`) for a graph with nonnegative weights. -/
theorem lemma8 (hw : IsDirectedWeight G w) (hc : 0 < c) {l : List (Finset V × Finset V)}
    {a : V → V → Option End} (h : DirectedGreedyRun G w c l) (ha : DirectedAssigns G l a) {v : ℝ}
    (hv : ∀ p ∈ l, directedDensity G w p.1 p.2 ≤ v) :
    (∀ i, √c * outLoad G w a i ≤ v) ∧ ∀ j, 1 / √c * inLoad G w a j ≤ v := by
  classical
  have hv0 : 0 ≤ v := by
    obtain ⟨⟨S, T⟩, l', rfl⟩ := List.exists_cons_of_ne_nil ha.ne_nil
    exact (directedDensity_nonneg hw S T).trans (hv (S, T) (by simp))
  -- `min (√c d_S, d_T / √c) ≤ √(d_S d_T) ≤ d(S, T) ≤ v`, in each iteration.
  have key : ∀ {S T : Finset V} {i j : V}, i ∈ S → j ∈ T →
      (∀ i' ∈ S, weightBetween G w {i} T ≤ weightBetween G w {i'} T) →
      (∀ j' ∈ T, weightBetween G w S {j} ≤ weightBetween G w S {j'}) →
      directedDensity G w S T ≤ v →
      min (√c * weightBetween G w {i} T) (1 / √c * weightBetween G w S {j}) ≤ v :=
    fun hi hj hS hT hd => ((min_le_sqrt_mul hc (weightBetween_nonneg hw _ _)
      (weightBetween_nonneg hw _ _)).trans (sqrt_mul_le_directedDensity hw hi hj hS hT)).trans hd
  induction ha with
  | start => simp [outLoad, inLoad, hv0]
  | @removeLeft S T l a k before mem ih =>
    obtain ⟨run, i, hi, j, hj, hS, hT, h'⟩ := h.of_cons_cons
    obtain ⟨ih1, ih2⟩ := ih run fun p hp => hv p (List.mem_cons_of_mem _ hp)
    have hk := key hi hj hS hT (hv (S, T) (by simp))
    obtain ⟨hle, h'⟩ | ⟨-, h'⟩ := h'
    · obtain rfl := erase_injOn _ mem hi (Prod.mk.inj h').1
      refine ⟨fun i' => ?_, fun j' => by rw [inLoad_removeLeft before mem]; exact ih2 j'⟩
      rw [outLoad_removeLeft before mem]
      split_ifs
      · rwa [min_eq_left hle] at hk
      · exact ih1 i'
    · exact absurd (Prod.mk.inj h').1 (erase_ne_self.2 mem)
  | @removeRight S T l a k before mem ih =>
    obtain ⟨run, i, hi, j, hj, hS, hT, h'⟩ := h.of_cons_cons
    obtain ⟨ih1, ih2⟩ := ih run fun p hp => hv p (List.mem_cons_of_mem _ hp)
    have hk := key hi hj hS hT (hv (S, T) (by simp))
    obtain ⟨-, h'⟩ | ⟨hlt, h'⟩ := h'
    · exact absurd (Prod.mk.inj h').2 (erase_ne_self.2 mem)
    · obtain rfl := erase_injOn _ mem hj (Prod.mk.inj h').2
      refine ⟨fun i' => by rw [outLoad_removeRight before mem]; exact ih1 i', fun j' => ?_⟩
      rw [inLoad_removeRight before mem]
      split_ifs
      · rwa [min_eq_right hlt.le] at hk
      · exact ih2 j'

/-- **Lemma 9** (`lem:9`) for a graph with nonnegative weights. -/
theorem lemma9 (hw : IsDirectedWeight G w) {l : List (Finset V × Finset V)}
    {S T : Finset V} (hS : S.Nonempty) (hT : T.Nonempty)
    (h : DirectedGreedyRun G w (#S / #T) l) (hl : ∃ p ∈ l, p.1 = ∅ ∨ p.2 = ∅) {v : ℝ}
    (hv : ∀ p ∈ l, directedDensity G w p.1 p.2 ≤ v) : 1 / 2 * directedDensity G w S T ≤ v := by
  have hS' : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have hT' : (0 : ℝ) < #T := by exact_mod_cast hT.card_pos
  obtain ⟨a, ha⟩ := h.exists_assigns
  have hc : (0 : ℝ) < #S / #T := div_pos hS' hT'
  have hc' := Real.sqrt_pos.2 hc
  obtain ⟨h1, h2⟩ := lemma8 hw hc h ha hv
  have key := lemma7 hw (ha.isDirectedAssignment hl) (D := v / √(#S / #T : ℝ))
    (D' := v / (1 / √(#S / #T : ℝ))) (fun i => by rw [le_div_iff₀' hc']; exact h1 i)
    (fun j => by rw [le_div_iff₀' (by positivity)]; exact h2 j) hS hT rfl
  rw [mul_div_cancel₀ _ hc'.ne', mul_div_cancel₀ _ (by positivity)] at key
  linarith

/-- The greedy algorithm terminates: from the current pair `S, T` it gets to a pair with an empty
set. -/
theorem DirectedGreedyRun.exists_empty_mem {S T : Finset V} {l : List (Finset V × Finset V)}
    (h : DirectedGreedyRun G w c ((S, T) :: l)) :
    ∃ l', DirectedGreedyRun G w c l' ∧ ∃ p ∈ l', p.1 = ∅ ∨ p.2 = ∅ := by
  classical
  induction hn : #S + #T generalizing S T l with
  | zero => exact ⟨_, h, (S, T), by simp, .inl (card_eq_zero.1 (Nat.add_eq_zero_iff.1 hn).1)⟩
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨_, h, (∅, T), by simp, .inl rfl⟩
    rcases T.eq_empty_or_nonempty with rfl | hT
    · exact ⟨_, h, (S, ∅), by simp, .inr rfl⟩
    obtain ⟨i, hi, leastS⟩ := exists_min_image S (fun i => weightBetween G w {i} T) hS
    obtain ⟨j, hj, leastT⟩ := exists_min_image T (fun j => weightBetween G w S {j}) hT
    have h1 := card_pos.2 hS
    have h2 := card_pos.2 hT
    rcases le_or_gt (√c * weightBetween G w {i} T) (1 / √c * weightBetween G w S {j}) with
      hle | hlt
    · exact ih (.removeLeft h hi hj leastS leastT hle) (by rw [card_erase_of_mem hi]; omega)
    · exact ih (.removeRight h hi hj leastS leastT hlt) (by rw [card_erase_of_mem hj]; omega)

theorem DirectedGreedyRun.univ_mem {l : List (Finset V × Finset V)}
    (h : DirectedGreedyRun G w c l) : (univ, univ) ∈ l := by
  induction h with
  | start => simp
  | removeLeft _ _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih
  | removeRight _ _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- The greedy algorithm terminates, for any nonempty set of values of `c`, and returns a pair of
sets. -/
theorem exists_isDirectedGreedyOutput (hw : IsDirectedWeight G w) {C : Set ℝ} (hC : C.Nonempty) :
    ∃ S T, IsDirectedGreedyOutput G w C S T := by
  have hl : ∀ c, ∃ l, DirectedGreedyRun G w c l ∧ ∃ p ∈ l, p.1 = ∅ ∨ p.2 = ∅ :=
    fun c => DirectedGreedyRun.exists_empty_mem (.start (G := G) (w := w))
  choose l hl hl' using hl
  obtain ⟨c₀, hc₀⟩ := hC
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨univ, univ, fun h => (not_isEmpty_iff.2 h hV).elim, l, fun c _ => ⟨hl c, hl' c⟩,
      ⟨c₀, hc₀, (hl c₀).univ_mem⟩, fun c _ p _ => by
        rw [Subsingleton.elim p.1 univ, Subsingleton.elim p.2 univ]⟩
  · obtain ⟨⟨S, T⟩, ⟨⟨c, hc, hS⟩, hne⟩, hmax⟩ := Set.exists_max_image
      {p : Finset V × Finset V | (∃ c ∈ C, p ∈ l c) ∧ p.1.Nonempty ∧ p.2.Nonempty}
      (fun p => directedDensity G w p.1 p.2) (Set.toFinite _)
      ⟨(univ, univ), ⟨c₀, hc₀, (hl c₀).univ_mem⟩, univ_nonempty, univ_nonempty⟩
    refine ⟨S, T, fun _ => hne, l, fun c _ => ⟨hl c, hl' c⟩, ⟨c, hc, hS⟩, fun c' hc' p hp => ?_⟩
    by_cases h : p.1.Nonempty ∧ p.2.Nonempty
    · exact hmax p ⟨⟨c', hc', hp⟩, h⟩
    · refine le_trans (le_of_eq ?_) (directedDensity_nonneg hw S T)
      rcases not_and_or.1 h with h' | h' <;> simp [not_nonempty_iff_eq_empty.1 h']

/-- **Remark 2** (`rem:2`) for a graph with nonnegative weights. -/
theorem remark2 (hw : IsDirectedWeight G w) {ε : ℝ} (hε : 0 ≤ ε) {C : Set ℝ}
    (hpos : ∀ c ∈ C, 0 < c)
    (hC : ∀ q ∈ ratios V, ∃ c ∈ C, c ≤ (1 + ε) * q ∧ q ≤ (1 + ε) * c) {S T : Finset V}
    (h : IsDirectedGreedyOutput G w C S T) :
    maxDirectedDensity G w ≤ 2 * (1 + ε) * directedDensity G w S T := by
  obtain ⟨-, l, hl, -, hmax⟩ := h
  have hd := directedDensity_nonneg hw S T
  rcases isEmpty_or_nonempty V with hV | hV
  · obtain ⟨S', T', h'⟩ := exists_directedDensity_eq_maxDirectedDensity G w
    rw [← h', Subsingleton.elim S' ∅, directedDensity_empty_left]
    positivity
  obtain ⟨S', T', hS', hT', h'⟩ := exists_nonempty_directedDensity_eq hw
  obtain ⟨c, hc, h1, h2⟩ := hC _ ⟨S', T', hS', hT', rfl⟩
  have hc0 := Real.sqrt_pos.2 (hpos c hc)
  obtain ⟨hrun, hend⟩ := hl c hc
  obtain ⟨a, ha⟩ := hrun.exists_assigns
  obtain ⟨h3, h4⟩ := lemma8 hw (hpos c hc) hrun ha (hmax c hc)
  have key := lemma7_approx hw (ha.isDirectedAssignment hend) (D := directedDensity G w S T / √c)
    (D' := directedDensity G w S T / (1 / √c)) (fun i => by rw [le_div_iff₀' hc0]; exact h3 i)
    (fun j => by rw [le_div_iff₀' (by positivity)]; exact h4 j) hS' hT' hε (hpos c hc) h1 h2
  rw [mul_div_cancel₀ _ hc0.ne', mul_div_cancel₀ _ (by positivity), h'] at key
  linarith

/-- **Theorem 4** (`thm:4`) for a graph with nonnegative weights. -/
theorem theorem4 (hw : IsDirectedWeight G w) {S T : Finset V}
    (h : IsDirectedGreedyOutput G w (ratios V) S T) :
    maxDirectedDensity G w ≤ 2 * directedDensity G w S T := by
  obtain ⟨-, l, hl, -, hmax⟩ := h
  rcases isEmpty_or_nonempty V with hV | hV
  · obtain ⟨S', T', h'⟩ := exists_directedDensity_eq_maxDirectedDensity G w
    rw [← h', Subsingleton.elim S' ∅, directedDensity_empty_left]
    exact mul_nonneg zero_le_two (directedDensity_nonneg hw S T)
  -- Lemma 9 for `c = |S*| / |T*|`, where `S*, T*` maximize the density.
  obtain ⟨S', T', hS', hT', h'⟩ := exists_nonempty_directedDensity_eq hw
  have hc : (#S' / #T' : ℝ) ∈ ratios V := ⟨S', T', hS', hT', rfl⟩
  have := lemma9 hw hS' hT' (hl _ hc).1 (hl _ hc).2 (hmax _ hc)
  rw [← h']
  linarith

end Weighted

/-- Each execution of the greedy algorithm constructs an assignment. -/
theorem DirectedGreedyRun.exists_assigns {l : List (Finset V × Finset V)}
    (h : DirectedGreedyRun G c l) : ∃ a, DirectedAssigns G l a :=
  Weighted.DirectedGreedyRun.exists_assigns (directedGreedyRun_iff_weighted.1 h)

theorem outLoad_eq_weighted (G : Digraph V) (a : V → V → Option End) (i : V) :
    (outLoad G a i : ℝ) = Weighted.outLoad G (fun _ _ => 1) a i := by
  simp [outLoad, Weighted.outLoad]

theorem inLoad_eq_weighted (G : Digraph V) (a : V → V → Option End) (j : V) :
    (inLoad G a j : ℝ) = Weighted.inLoad G (fun _ _ => 1) a j := by
  simp [inLoad, Weighted.inLoad]

theorem outLoad_le_maxOutLoad (G : Digraph V) (a : V → V → Option End) (i : V) :
    outLoad G a i ≤ maxOutLoad G a := le_sup (f := outLoad G a) (mem_univ i)

theorem inLoad_le_maxInLoad (G : Digraph V) (a : V → V → Option End) (j : V) :
    inLoad G a j ≤ maxInLoad G a := le_sup (f := inLoad G a) (mem_univ j)

/-- **Lemma 7** (`lem:7`). For every assignment of the edges to their ends, the maximum of
`d(S, T)` over the pairs with `|S| / |T| = c` is at most `√c d_out^max + d_in^max / √c`. -/
theorem lemma7 {a : V → V → Option End} (ha : IsDirectedAssignment G a) {S T : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) (hc : #S / #T = c) :
    directedDensity G S T ≤ √c * maxOutLoad G a + 1 / √c * maxInLoad G a := by
  rw [directedDensity_eq_weighted]
  refine Weighted.lemma7 (Weighted.isDirectedWeight_one G) ha (fun i => ?_) (fun j => ?_) hS hT hc
  · rw [← outLoad_eq_weighted]
    exact_mod_cast outLoad_le_maxOutLoad G a i
  · rw [← inLoad_eq_weighted]
    exact_mod_cast inLoad_le_maxInLoad G a j

/-- **Lemma 8** (`lem:8`). Let `v` be the maximum value of `d(S, T)` for all pairs of sets `S, T`
obtained during the execution of the greedy algorithm for a particular value of `c`. Then
`√c d_out^max ≤ v` and `d_in^max / √c ≤ v`, for the assignment that the execution constructs. -/
theorem lemma8 (hc : 0 < c) {l : List (Finset V × Finset V)} {a : V → V → Option End}
    (h : DirectedGreedyRun G c l) (ha : DirectedAssigns G l a) {v : ℝ}
    (hv : IsGreatest {d | ∃ p ∈ l, d = directedDensity G p.1 p.2} v) :
    √c * maxOutLoad G a ≤ v ∧ 1 / √c * maxInLoad G a ≤ v := by
  obtain ⟨h1, h2⟩ := Weighted.lemma8 (Weighted.isDirectedWeight_one G) hc
    (directedGreedyRun_iff_weighted.1 h) ha
    fun p hp => by simpa [directedDensity_eq_weighted] using hv.2 ⟨p, hp, rfl⟩
  simp only [← outLoad_eq_weighted, ← inLoad_eq_weighted] at h1 h2
  have hv0 : 0 ≤ v := by
    obtain ⟨p, -, rfl⟩ := hv.1
    unfold directedDensity
    positivity
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [maxOutLoad, maxInLoad, hv0]
  · obtain ⟨i, -, hi⟩ := exists_mem_eq_sup univ univ_nonempty (outLoad G a)
    obtain ⟨j, -, hj⟩ := exists_mem_eq_sup univ univ_nonempty (inLoad G a)
    exact ⟨by simpa [maxOutLoad, hi] using h1 i, by simpa [maxInLoad, hj] using h2 j⟩

/-- **Lemma 9** (`lem:9`). Let `v` be the maximum value of `d(S, T)` for all pairs of sets `S, T`
obtained during the execution of the greedy algorithm for a particular value of `c`. Then `v` is at
least half of the maximum of `d(S, T)` over the pairs with `|S| / |T| = c`. -/
theorem lemma9 {l : List (Finset V × Finset V)} (h : DirectedGreedyRun G c l)
    (hl : ∃ p ∈ l, p.1 = ∅ ∨ p.2 = ∅) {v : ℝ}
    (hv : IsGreatest {d | ∃ p ∈ l, d = directedDensity G p.1 p.2} v) {S T : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) (hc : #S / #T = c) :
    1 / 2 * directedDensity G S T ≤ v := by
  subst hc
  rw [directedDensity_eq_weighted]
  exact Weighted.lemma9 (Weighted.isDirectedWeight_one G) hS hT
    (directedGreedyRun_iff_weighted.1 h) hl
    fun p hp => by simpa [directedDensity_eq_weighted] using hv.2 ⟨p, hp, rfl⟩

/-- **Section 5.2** (`sec5:ratio-differs`). The maximizing pair of Lemma 9 need not satisfy
`|S| / |T| = c`: for the graph with the vertices `0, 1` and the edge from `0` to `1`, and `c = 2`,
no pair of maximum density of a complete execution has that ratio. -/
theorem greedy_ratio_ne : (2 : ℝ) ∈ ratios (Fin 2) ∧
    ∀ l, DirectedGreedyRun oneEdge 2 l → (∃ p ∈ l, p.1 = ∅ ∨ p.2 = ∅) →
      ∀ p ∈ l, (∀ p' ∈ l, directedDensity oneEdge p'.1 p'.2 ≤ directedDensity oneEdge p.1 p.2) →
        (#p.1 : ℝ) / #p.2 ≠ 2 := by
  -- The first iteration removes a vertex from `S`.
  have key : ∀ l, DirectedGreedyRun oneEdge 2 l → ∀ p ∈ l, p.1 = univ → p.2 = univ := by
    intro l h
    induction h with
    | start => simp
    | @removeLeft S T l i j _ memS _ _ _ _ ih =>
      intro p hp h1
      obtain rfl | hp := List.mem_cons.1 hp
      · have := h1.ge (mem_univ i)
        simp at this
      · exact ih p hp h1
    | @removeRight S T l i j run _ _ leastS _ lt ih =>
      intro p hp h1
      obtain rfl | hp := List.mem_cons.1 hp
      · obtain rfl : S = univ := h1
        have h0 : #(edgesBetween oneEdge {(1 : Fin 2)} T) = 0 := by
          rw [card_eq_zero]
          ext e
          simp +contextual [mem_edgesBetween, oneEdge]
        have h2 := leastS 1 (mem_univ _)
        rw [h0, Nat.le_zero] at h2
        rw [h2, Nat.cast_zero, mul_zero] at lt
        exact absurd lt (not_lt.2 (by positivity))
      · exact ih p hp h1
  refine ⟨two_mem_ratios, fun l h _ p hp _ h2 => ?_⟩
  have hS : #p.1 ≤ 2 := card_le_univ p.1
  have hT0 : (#p.2 : ℝ) ≠ 0 := fun h0 => by simp [h0] at h2
  have h3 : #p.1 = 2 * #p.2 := by
    rw [div_eq_iff hT0] at h2
    exact_mod_cast h2
  have hT0' : #p.2 ≠ 0 := by exact_mod_cast hT0
  have h4 : p.1 = univ := (card_eq_iff_eq_univ _).1 (by simp; omega)
  have h5 := key l h p hp h4
  rw [h5] at h3
  simp at h3
  omega

/-- **Theorem 4** (`thm:4`). The greedy algorithm, run for each possible value of the ratio
`|S| / |T|`, gives a 2-approximation for `d(G)`: it returns a pair of sets, and each pair that it
can return has at least half of the maximum density. -/
theorem theorem4 [Nonempty V] (G : Digraph V) :
    (∃ S T, IsDirectedGreedyOutput G (ratios V) S T) ∧
      ∀ S T, IsDirectedGreedyOutput G (ratios V) S T →
        maxDirectedDensity G ≤ 2 * directedDensity G S T := by
  simp only [isDirectedGreedyOutput_iff_weighted, maxDirectedDensity_eq_weighted,
    directedDensity_eq_weighted]
  exact ⟨Weighted.exists_isDirectedGreedyOutput (Weighted.isDirectedWeight_one G)
    ⟨_, univ, univ, univ_nonempty, univ_nonempty, rfl⟩,
    fun S T => Weighted.theorem4 (Weighted.isDirectedWeight_one G)⟩

/-- **Remark 2** (`rem:2`). If the greedy algorithm runs only for values of `c` that approximate
every possible ratio `|S| / |T|` within a factor `1 + ε`, such as the `O(log n / ε)` values
`guesses n ε`, this loses only a factor `1 + ε` in the approximation ratio. -/
theorem remark2 {ε : ℝ} (hε : 0 < ε) {C : Set ℝ} (hpos : ∀ c ∈ C, 0 < c)
    (hC : ∀ q ∈ ratios V, ∃ c ∈ C, c ≤ (1 + ε) * q ∧ q ≤ (1 + ε) * c) {S T : Finset V}
    (h : IsDirectedGreedyOutput G C S T) :
    maxDirectedDensity G ≤ 2 * (1 + ε) * directedDensity G S T := by
  simp only [isDirectedGreedyOutput_iff_weighted, maxDirectedDensity_eq_weighted,
    directedDensity_eq_weighted] at h ⊢
  exact Weighted.remark2 (Weighted.isDirectedWeight_one G) hε.le hpos hC h

/-- **Section 5.2** (`sec5:time.values`). To get a `(2 + ε)`-approximation, it is enough to run the
greedy algorithm for `O(log n / ε)` values of `c`. -/
theorem greedy_two_add {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hV : 2 ≤ Fintype.card V) :
    ∃ C : Finset ℝ, #C ≤ 16 * (Real.log (Fintype.card V) / ε) ∧ (∀ c ∈ C, 0 < c) ∧
      ∀ G : Digraph V, (∃ S T, IsDirectedGreedyOutput G C S T) ∧
        ∀ S T, IsDirectedGreedyOutput G C S T →
          maxDirectedDensity G ≤ (2 + ε) * directedDensity G S T := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨h1, h2⟩ := guesses_spec hV (half_pos hε) (by linarith)
  have hC := h2 V rfl
  have hpos : ∀ c ∈ guesses (Fintype.card V) (ε / 2), 0 < c :=
    fun c hc => pos_of_mem_guesses (half_pos hε) hc
  refine ⟨guesses (Fintype.card V) (ε / 2), h1.trans (le_of_eq ?_), hpos, fun G => ⟨?_, ?_⟩⟩
  · field_simp
    ring
  · obtain ⟨c, hc, -⟩ := hC _ ⟨univ, univ, univ_nonempty, univ_nonempty, rfl⟩
    simp only [isDirectedGreedyOutput_iff_weighted]
    exact Weighted.exists_isDirectedGreedyOutput (Weighted.isDirectedWeight_one G) ⟨c, hc⟩
  · intro S T h
    refine (remark2 (half_pos hε) hpos hC h).trans (le_of_eq ?_)
    ring

end Charikar2000
