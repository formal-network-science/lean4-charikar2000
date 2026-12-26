module

public import Charikar2000.Section2.LinearProgram
public import Charikar2000.Section3.Greedy
public import Charikar2000.Section5.Greedy

/-! # Section 6: weights on the edges, and disjoint sets -/

@[expose] public section

namespace Charikar2000

open Finset Set

variable {V : Type*} [Fintype V]

/-! ### Weights -/

/-- **Section 6** (`sec6:weights`). All the algorithms presented in the paper generalize to the
setting where edges have (nonnegative) weights: the exact algorithms for `f(G)` and `d(G)` by linear
programming, and the greedy algorithms with their approximation ratio of 2. The running times of the
greedy algorithms for weighted graphs are in `Charikar2000.RunningTimes`. -/
theorem weights [Nonempty V] :
    (∀ (G : SimpleGraph V) (w : Sym2 V → ℝ), Weighted.IsWeight G w →
      ((∃ x y, Weighted.LPOptimal G w x y) ∧ ∀ x y, Weighted.LPOptimal G w x y →
        Weighted.maxDensity G w = Weighted.lpValue G w x ∧
          ∃ i, Weighted.density G w (levelSet y (y i)) = Weighted.maxDensity G w) ∧
      ((∃ S, Weighted.IsGreedyOutput G w S) ∧ ∀ S, Weighted.IsGreedyOutput G w S →
        Weighted.maxDensity G w ≤ 2 * Weighted.density G w S)) ∧
    ∀ (G : Digraph V) (w : V → V → ℝ), Weighted.IsDirectedWeight G w →
      ((∀ c, ∃ x s t, Weighted.DirectedLPOptimal G w c x s t) ∧
        IsGreatest {v | ∃ c ∈ ratios V, ∃ x s t, Weighted.DirectedLPOptimal G w c x s t ∧
          v = Weighted.directedLPValue G w x} (Weighted.maxDirectedDensity G w) ∧
        ∀ (x : ℝ → V → V → ℝ) (s t : ℝ → V → ℝ),
          (∀ c ∈ ratios V, Weighted.DirectedLPOptimal G w c (x c) (s c) (t c)) →
            ∀ c ∈ ratios V, (∀ c' ∈ ratios V,
              Weighted.directedLPValue G w (x c') ≤ Weighted.directedLPValue G w (x c)) →
                ∃ r ∈ range (s c) ∪ range (t c),
                  Weighted.directedDensity G w (levelSet (s c) r) (levelSet (t c) r) =
                    Weighted.maxDirectedDensity G w) ∧
      ((∃ S T, Weighted.IsDirectedGreedyOutput G w (ratios V) S T) ∧
        ∀ S T, Weighted.IsDirectedGreedyOutput G w (ratios V) S T →
          Weighted.maxDirectedDensity G w ≤ 2 * Weighted.directedDensity G w S T) := by
  exact ⟨fun G w hw => ⟨⟨(Weighted.theorem1 hw).1, fun x y h =>
      ⟨(Weighted.theorem1 hw).2 x y h, Weighted.theorem1_computed hw h⟩⟩,
    Weighted.exists_isGreedyOutput hw, fun S => Weighted.theorem2 hw⟩, fun G w hw =>
    ⟨⟨Weighted.exists_directedLPOptimal hw, Weighted.theorem3 hw subset_rfl, fun x s t h c hc =>
      Weighted.theorem3_computed hw subset_rfl h hc⟩, Weighted.exists_isDirectedGreedyOutput hw
        ⟨_, univ, univ, univ_nonempty, univ_nonempty, rfl⟩, fun S T => Weighted.theorem4 hw⟩⟩

/-! ### Disjoint sets -/

/-- The density `d'(G)`, the maximum of `d(S, T)` over the disjoint sets `S, T ⊆ V`. -/
noncomputable def maxDisjointDensity (G : Digraph V) : ℝ :=
  ⨆ p : {p : Finset V × Finset V // Disjoint p.1 p.2}, directedDensity G p.1.1 p.1.2

/-- The graph without its loops, which no pair of disjoint sets sees. -/
def withoutLoops (G : Digraph V) : Digraph V := ⟨fun i j => G.Adj i j ∧ i ≠ j⟩

theorem card_edgesBetween_withoutLoops {G : Digraph V} {S T : Finset V} (h : Disjoint S T) :
    edgesBetween (withoutLoops G) S T = edgesBetween G S T := by
  ext e
  simp only [mem_edgesBetween, withoutLoops]
  refine ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, fun he => ?_⟩, h'.2⟩⟩
  exact Finset.disjoint_left.1 h h'.2.1 (he ▸ h'.2.2)

open scoped Classical in
/-- Four times the expected number of edges from `S'` to `T'` when each vertex of `S ∩ T` is kept in
one of the two sets, chosen at random: an edge has the factor `2` for each of its ends that is in
only one of the sets. -/
noncomputable def splitWeight (G : Digraph V) (S T : Finset V) : ℕ :=
  ∑ e ∈ edgesBetween G S T, (if e.1 ∈ T then 1 else 2) * if e.2 ∈ S then 1 else 2

theorem card_le_splitWeight (G : Digraph V) (S T : Finset V) :
    #(edgesBetween G S T) ≤ splitWeight G S T := by
  rw [card_eq_sum_ones]
  refine sum_le_sum fun e _ => ?_
  split_ifs <;> norm_num

theorem splitWeight_of_disjoint (G : Digraph V) {S T : Finset V} (h : Disjoint S T) :
    splitWeight G S T = 4 * #(edgesBetween G S T) := by
  rw [splitWeight, card_eq_sum_ones, mul_sum]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨-, h1, h2⟩ := mem_edgesBetween.1 he
  have h3 : e.2 ∉ S := fun h' => Finset.disjoint_left.1 h h' h2
  simp [Finset.disjoint_left.1 h h1, h3]

open scoped Classical in
theorem splitWeight_eq (G : Digraph V) (S T : Finset V) :
    splitWeight G S T = ∑ i, ∑ j, if G.Adj i j then
      (if i ∈ S then if i ∈ T then 1 else 2 else 0) *
        (if j ∈ T then if j ∈ S then 1 else 2 else 0) else 0 := by
  rw [splitWeight, edgesBetween, sum_filter, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h1 : G.Adj i j <;> by_cases h2 : i ∈ S <;> by_cases h3 : j ∈ T <;> simp [h1, h2, h3]

open scoped Classical in
/-- The average of the two choices for a vertex `v` of `S ∩ T` is the weight before the choice. -/
theorem splitWeight_erase_add {G : Digraph V} (hG : ∀ i, ¬ G.Adj i i) {S T : Finset V} {v : V}
    (hS : v ∈ S) (hT : v ∈ T) : splitWeight G S (T.erase v) + splitWeight G (S.erase v) T =
      2 * splitWeight G S T := by
  simp only [splitWeight_eq, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : G.Adj i j
  · simp only [hij, ite_true, Finset.mem_erase]
    by_cases hi : i = v <;> by_cases hj : j = v
    · exact absurd (hi.trans hj.symm ▸ hij) (hG j)
    · subst hi
      simp [hS, hT, hj]
    · subst hj
      simp [hS, hT, hi]
    · simp only [hi, hj, ne_eq, not_false_eq_true, true_and]
      ring
  · simp [hij]

/-- Sets of fewer vertices with at least a quarter of the edges have at least a quarter of the
density. -/
theorem directedDensity_le_four_mul {G G' : Digraph V} {S T S' T' : Finset V} (hS : S' ⊆ S)
    (hT : T' ⊆ T) (h : #(edgesBetween G S T) ≤ 4 * #(edgesBetween G' S' T')) :
    directedDensity G S T ≤ 4 * directedDensity G' S' T' := by
  unfold directedDensity
  rcases Nat.eq_zero_or_pos #(edgesBetween G' S' T') with h0 | h0
  · have : #(edgesBetween G S T) = 0 := by omega
    simp [this, h0]
  · obtain ⟨e, he⟩ := card_pos.1 h0
    have h1 : (0 : ℝ) < #S' := by
      exact_mod_cast card_pos.2 ⟨_, (mem_edgesBetween.1 he).2.1⟩
    have h2 : (0 : ℝ) < #T' := by
      exact_mod_cast card_pos.2 ⟨_, (mem_edgesBetween.1 he).2.2⟩
    have h3 : (#S' : ℝ) ≤ #S := by exact_mod_cast Finset.card_le_card hS
    have h4 : (#T' : ℝ) ≤ #T := by exact_mod_cast Finset.card_le_card hT
    rw [← mul_div_assoc]
    gcongr
    exact_mod_cast h

/-- In a graph without loops, any two sets `S` and `T` contain disjoint sets of at least a quarter
of their density. -/
theorem exists_disjoint {G : Digraph V} (hG : ∀ i, ¬ G.Adj i i) (S T : Finset V) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, Disjoint S' T' ∧ directedDensity G S T ≤ 4 * directedDensity G S' T' := by
  classical
  have key : ∀ (k : ℕ) (S T : Finset V), #(S ∩ T) = k → ∃ S' ⊆ S, ∃ T' ⊆ T, Disjoint S' T' ∧
      splitWeight G S T ≤ splitWeight G S' T' := by
    intro k
    induction k with
    | zero => exact fun S T h =>
        ⟨S, subset_rfl, T, subset_rfl, disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 h), le_rfl⟩
    | succ k ih =>
      intro S T h
      obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < #(S ∩ T))
      obtain ⟨hS, hT⟩ := Finset.mem_inter.1 hv
      have hsum := splitWeight_erase_add hG hS hT
      rcases le_total (splitWeight G (S.erase v) T) (splitWeight G S (T.erase v)) with hle | hle
      · obtain ⟨S', hS', T', hT', hd, h'⟩ := ih S (T.erase v) (by
          rw [Finset.inter_erase, card_erase_of_mem hv, h, Nat.add_sub_cancel])
        exact ⟨S', hS', T', hT'.trans (Finset.erase_subset _ _), hd, by omega⟩
      · obtain ⟨S', hS', T', hT', hd, h'⟩ := ih (S.erase v) T (by
          rw [Finset.erase_inter, card_erase_of_mem hv, h, Nat.add_sub_cancel])
        exact ⟨S', hS'.trans (Finset.erase_subset _ _), T', hT', hd, by omega⟩
  obtain ⟨S', hS', T', hT', hd, h⟩ := key _ S T rfl
  refine ⟨S', hS', T', hT', hd, directedDensity_le_four_mul hS' hT' ?_⟩
  rw [← splitWeight_of_disjoint G hd]
  exact (card_le_splitWeight G S T).trans h

theorem directedDensity_le_maxDisjointDensity (G : Digraph V) {S T : Finset V}
    (h : Disjoint S T) : directedDensity G S T ≤ maxDisjointDensity G :=
  le_ciSup (f := fun p : {p : Finset V × Finset V // Disjoint p.1 p.2} =>
    directedDensity G p.1.1 p.1.2) (Set.finite_range _).bddAbove ⟨(S, T), h⟩

/-- The maximum in the definition of `d'(G)` is attained. -/
theorem exists_directedDensity_eq_maxDisjointDensity (G : Digraph V) :
    ∃ S T, Disjoint S T ∧ directedDensity G S T = maxDisjointDensity G := by
  have : Nonempty {p : Finset V × Finset V // Disjoint p.1 p.2} :=
    ⟨⟨(∅, ∅), Finset.disjoint_empty_left _⟩⟩
  obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite
    (f := fun p : {p : Finset V × Finset V // Disjoint p.1 p.2} => directedDensity G p.1.1 p.1.2)
  exact ⟨p.1.1, p.1.2, p.2, hp⟩

/-- `d'(G)` and the density `d` of the graph without its loops differ by at most a factor 4: an
approximation of the value `d` is one of the value `d'(G)`. -/
theorem maxDisjointDensity_le (G : Digraph V) :
    maxDisjointDensity G ≤ maxDirectedDensity (withoutLoops G) ∧
      maxDirectedDensity (withoutLoops G) ≤ 4 * maxDisjointDensity G := by
  constructor
  · obtain ⟨S, T, hd, h⟩ := exists_directedDensity_eq_maxDisjointDensity G
    rw [← h, directedDensity, ← card_edgesBetween_withoutLoops hd]
    exact directedDensity_le_maxDirectedDensity (withoutLoops G) S T
  · obtain ⟨S, T, h⟩ := exists_directedDensity_eq_maxDirectedDensity (withoutLoops G)
    obtain ⟨S', -, T', -, hd, h'⟩ := exists_disjoint (G := withoutLoops G) (fun i h => h.2 rfl) S T
    rw [← h]
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ zero_le_four)
    rw [directedDensity, card_edgesBetween_withoutLoops hd]
    exact directedDensity_le_maxDisjointDensity G hd

/-- **Section 6** (`sec6:disjoint`). Any `α`-approximation algorithm for `d(G)` can be used to
obtain an `O(α)`-approximation for `d'(G)`: from a pair `S, T` that approximates `d` within `α` for
the graph without its loops, one gets disjoint sets that approximate `d'(G)` within `4α`. The loops
have to be removed first: a graph with a single loop has `d(G) = 1` and `d'(G) = 0`.
`Charikar2000.disjoint_time` computes the sets in time `O(n + m)`. -/
theorem disjoint_approximation (G : Digraph V) {α : ℝ} (hα : 0 ≤ α) {S T : Finset V}
    (h : maxDirectedDensity (withoutLoops G) ≤ α * directedDensity (withoutLoops G) S T) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, Disjoint S' T' ∧
      maxDisjointDensity G ≤ 4 * α * directedDensity G S' T' := by
  obtain ⟨S', hS, T', hT, hd, h'⟩ := exists_disjoint (G := withoutLoops G) (fun i h => h.2 rfl) S T
  refine ⟨S', hS, T', hT, hd, ?_⟩
  have h2 : directedDensity G S' T' = directedDensity (withoutLoops G) S' T' := by
    rw [directedDensity, directedDensity, card_edgesBetween_withoutLoops hd]
  calc maxDisjointDensity G ≤ α * directedDensity (withoutLoops G) S T :=
        (maxDisjointDensity_le G).1.trans h
    _ ≤ α * (4 * directedDensity (withoutLoops G) S' T') := mul_le_mul_of_nonneg_left h' hα
    _ = 4 * α * directedDensity G S' T' := by rw [h2]; ring

end Charikar2000
