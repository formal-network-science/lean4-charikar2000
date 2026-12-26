module

public import Charikar2000.Basic.MeasureTheory.Level
public import Charikar2000.Section1

/-! # Section 2: the exact algorithm for `f(G)`

The linear program (1)-(5), Lemmas 1 and 2 and Theorem 1, first for nonnegative weights and then as
the paper states them. -/

@[expose] public section

namespace Charikar2000

open Finset MeasureTheory Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
/-- The solution of the linear program in the proof of Lemma 1, for the set `S`: the variables of
the vertices of `S` and of the edges of `E(S)` are `1 / |S|`, and the others are `0`. These are the
integral solutions of Section 2. For the empty set it is the solution `0`. -/
noncomputable def setSolutionEdge (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) : ℝ :=
  if e ∈ inducedEdges G S then 1 / #S else 0

open scoped Classical in
@[inherit_doc setSolutionEdge]
noncomputable def setSolutionVertex (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 / #S else 0

/-! ### The sets `S(r)` -/

/-- The smaller of the values of `y` at the two ends of an edge. -/
noncomputable def edgeMin (y : V → ℝ) (e : Sym2 V) : ℝ :=
  e.lift ⟨fun i j => min (y i) (y j), fun _ _ => min_comm _ _⟩

omit [Fintype V] in
theorem edgeMin_mk (y : V → ℝ) (i j : V) : edgeMin y s(i, j) = min (y i) (y j) := rfl

omit [Fintype V] in
theorem edgeMin_nonneg {y : V → ℝ} (hy : ∀ i, 0 ≤ y i) (e : Sym2 V) : 0 ≤ edgeMin y e := by
  induction e with | _ i j => exact le_min (hy i) (hy j)

/-- `E(S(r))` consists of the edges `ij` with `r ≤ min (y_i, y_j)`: this is the set that the paper
writes `E(r)`. -/
theorem mem_inducedEdges_levelSet {y : V → ℝ} {r : ℝ} {e : Sym2 V} :
    e ∈ inducedEdges G (levelSet y r) ↔ e ∈ G.edgeSet ∧ r ≤ edgeMin y e := by
  induction e with | _ i j => simp [mk_mem_inducedEdges, mem_levelSet, edgeMin_mk]

/-- **Section 2** (`lem:2.sets`). The sets `S(r)` are the empty set and the sets `S(y_i)` for
`i ∈ V`. -/
theorem levelSet_eq_empty_or (y : V → ℝ) (r : ℝ) :
    levelSet y r = ∅ ∨ ∃ i, levelSet y r = levelSet y (y i) := by
  refine (levelSet y r).eq_empty_or_nonempty.imp_right fun h => ?_
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ y h
  refine ⟨i, Finset.ext fun j => ⟨fun hj => mem_levelSet.2 (hmin j hj), fun hj => ?_⟩⟩
  exact mem_levelSet.2 ((mem_levelSet.1 hi).trans (mem_levelSet.1 hj))

theorem card_levelSet (y : V → ℝ) (r : ℝ) :
    (#(levelSet y r) : ℝ) = ∑ i, 1 * levelIndicator (y i) r := by
  classical simp [levelSet, levelIndicator_eq]

theorem sum_inducedEdges_levelSet (G : SimpleGraph V) (w : Sym2 V → ℝ) (y : V → ℝ) (r : ℝ) :
    ∑ e ∈ inducedEdges G (levelSet y r), w e =
      ∑ e ∈ inducedEdges G univ, w e * levelIndicator (edgeMin y e) r := by
  classical
  simp only [levelIndicator_eq, mul_ite, mul_one, mul_zero, ← sum_filter]
  refine sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
  rw [mem_inducedEdges_levelSet]
  simp [mem_inducedEdges]

theorem LPFeasible.le_edgeMin {x : Sym2 V → ℝ} {y : V → ℝ} (h : LPFeasible G x y) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : x e ≤ edgeMin y e := by
  induction e with | _ i j => exact le_min (h.edge_le i j he).1 (h.edge_le i j he).2

namespace Weighted

variable {w x : Sym2 V → ℝ} {y : V → ℝ}

/-- **Lemma 1** (`lem:1`) for a graph with weights. -/
theorem lemma1 (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) :
    LPFeasible G (setSolutionEdge G S) (setSolutionVertex S) ∧
      lpValue G w (setSolutionEdge G S) = density G w S := by
  classical
  refine ⟨⟨fun i j hij => ?_, ?_, fun i j _ => ?_, fun i => ?_⟩, ?_⟩
  · by_cases h : i ∈ S ∧ j ∈ S
    · simp [setSolutionEdge, setSolutionVertex, mk_mem_inducedEdges, hij, h]
    · have : 0 ≤ setSolutionVertex S i ∧ 0 ≤ setSolutionVertex S j := by
        constructor <;> unfold setSolutionVertex <;> split <;> positivity
      simpa [setSolutionEdge, mk_mem_inducedEdges, hij, h] using this
  · simpa [setSolutionVertex] using mul_inv_le_one
  · unfold setSolutionEdge; split <;> positivity
  · unfold setSolutionVertex; split <;> positivity
  · have : ((inducedEdges G univ).filter fun e => e ∈ inducedEdges G S) = inducedEdges G S := by
      ext e; simp +contextual [mem_inducedEdges]
    simp only [lpValue, setSolutionEdge, density, mul_ite, mul_zero, ← sum_filter, this, ← sum_mul,
      div_eq_mul_inv, one_mul]

/-- `∫_0^∞ |S(r)| dr = ∑ y_i`. -/
theorem _root_.Charikar2000.integral_card_levelSet (hy : ∀ i, 0 ≤ y i) :
    ∫ r in Ioi 0, (#(levelSet y r) : ℝ) = ∑ i, y i := by
  simp_rw [card_levelSet]
  rw [integral_sum_levelIndicator _ _ fun i _ => hy i]
  simp

theorem _root_.Charikar2000.integrableOn_card_levelSet (y : V → ℝ) :
    IntegrableOn (fun r => (#(levelSet y r) : ℝ)) (Ioi 0) := by
  simp_rw [card_levelSet]
  exact integrableOn_sum_levelIndicator _ _ _

/-- `∫_0^∞ |E(r)| dr = ∑ min (y_i, y_j)`, over the edges. -/
theorem integral_sum_levelSet (G : SimpleGraph V) (w : Sym2 V → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∫ r in Ioi 0, ∑ e ∈ inducedEdges G (levelSet y r), w e =
      ∑ e ∈ inducedEdges G univ, w e * edgeMin y e := by
  simp_rw [sum_inducedEdges_levelSet]
  exact integral_sum_levelIndicator _ _ fun e _ => edgeMin_nonneg hy e

theorem integrableOn_sum_levelSet (G : SimpleGraph V) (w : Sym2 V → ℝ) (y : V → ℝ) :
    IntegrableOn (fun r => ∑ e ∈ inducedEdges G (levelSet y r), w e) (Ioi 0) := by
  simp_rw [sum_inducedEdges_levelSet]
  exact integrableOn_sum_levelIndicator _ _ _

/-- The value of a solution is at most `∑ min (y_i, y_j)`: the proof of Lemma 2 can suppose that
`x_ij = min (y_i, y_j)`. -/
theorem lpValue_le_sum_edgeMin (hw : IsWeight G w) (h : LPFeasible G x y) :
    lpValue G w x ≤ ∑ e ∈ inducedEdges G univ, w e * edgeMin y e :=
  sum_le_sum fun e he =>
    have he := (mem_inducedEdges.1 he).1
    mul_le_mul_of_nonneg_left (h.le_edgeMin he) (hw e he)

/-- **Lemma 2** (`lem:2`) for a graph with nonnegative weights.

Departure from the paper: it supposes that `|E(r)| / |S(r)| ≥ v` for no `r`, and integrates
`|E(r)| < v |S(r)|`. This inequality is not strict where `S(r)` is empty. The proof integrates
`|E(r)| ≤ v' |S(r)|` instead, for the largest density `v'` of the sets `S(r)`. -/
theorem lemma2 (hw : IsWeight G w) (h : LPFeasible G x y) :
    ∃ r > 0, lpValue G w x ≤ density G w (levelSet y r) := by
  obtain ⟨_, ⟨r, hr, rfl⟩, hmax⟩ := Set.exists_max_image (levelSet y '' Ioi 0) (density G w)
    (Set.toFinite _) ⟨_, 1, one_pos, rfl⟩
  refine ⟨r, hr, ?_⟩
  set v := density G w (levelSet y r)
  calc lpValue G w x ≤ ∑ e ∈ inducedEdges G univ, w e * edgeMin y e := lpValue_le_sum_edgeMin hw h
    _ = ∫ r in Ioi 0, ∑ e ∈ inducedEdges G (levelSet y r), w e :=
        (integral_sum_levelSet G w h.nonneg).symm
    _ ≤ ∫ r in Ioi 0, v * #(levelSet y r) := by
        refine setIntegral_mono_on (integrableOn_sum_levelSet G w y)
          ((integrableOn_card_levelSet y).const_mul v) measurableSet_Ioi fun r' hr' => ?_
        rw [← density_mul_card]
        exact mul_le_mul_of_nonneg_right (hmax _ ⟨r', hr', rfl⟩) (Nat.cast_nonneg _)
    _ = v * ∑ i, y i := by rw [integral_const_mul, integral_card_levelSet h.nonneg]
    _ ≤ v := mul_le_of_le_one_right (density_nonneg hw _) h.sum_le

/-- **Section 2** (`lem:2.levels`) for a graph with nonnegative weights: the sets `S(y_i)` are
enough. -/
theorem lemma2_levels [Nonempty V] (hw : IsWeight G w) (h : LPFeasible G x y) :
    ∃ i, lpValue G w x ≤ density G w (levelSet y (y i)) := by
  obtain ⟨r, -, hr⟩ := lemma2 hw h
  obtain h0 | ⟨i, hi⟩ := levelSet_eq_empty_or y r
  · rw [h0, density_empty] at hr
    exact ⟨Classical.arbitrary V, hr.trans (density_nonneg hw _)⟩
  · exact ⟨i, hi ▸ hr⟩

/-- An optimal solution, given by Lemma 1 for a set of maximum density. -/
theorem exists_lpOptimal (hw : IsWeight G w) : ∃ x y, LPOptimal G w x y := by
  obtain ⟨S, hS⟩ := exists_density_eq_maxDensity G w
  obtain ⟨h, hv⟩ := lemma1 G w S
  refine ⟨_, _, h, fun x' y' h' => ?_⟩
  obtain ⟨r, -, hr⟩ := lemma2 hw h'
  exact (hr.trans (density_le_maxDensity G w _)).trans_eq (hS.symm.trans hv.symm)

/-- **Theorem 1** (`thm:1`) for a graph with nonnegative weights. -/
theorem theorem1 (hw : IsWeight G w) : (∃ x y, LPOptimal G w x y) ∧ ∀ x y, LPOptimal G w x y →
    maxDensity G w = lpValue G w x := by
  refine ⟨exists_lpOptimal hw, fun x y h => le_antisymm ?_ ?_⟩
  · obtain ⟨S, hS⟩ := exists_density_eq_maxDensity G w
    obtain ⟨h', hv⟩ := lemma1 G w S
    exact (hS.symm.trans hv.symm).trans_le (h.le_value _ _ h')
  · obtain ⟨r, -, hr⟩ := lemma2 hw h.feasible
    exact hr.trans (density_le_maxDensity G w _)

/-- **Theorem 1** (`thm:1.computed`), the second part, for a graph with nonnegative weights. -/
theorem theorem1_computed [Nonempty V] (hw : IsWeight G w) (h : LPOptimal G w x y) :
    ∃ i, density G w (levelSet y (y i)) = maxDensity G w := by
  obtain ⟨i, hi⟩ := lemma2_levels hw h.feasible
  exact ⟨i, (density_le_maxDensity G w _).antisymm (((theorem1 hw).2 x y h).trans_le hi)⟩

end Weighted

variable {x : Sym2 V → ℝ} {y : V → ℝ}

/-- **Lemma 1** (`lem:1`). For any `S ⊆ V`, the value of the linear program (1)-(5) is at least
`f(S)`: it has a feasible solution of value `f(S)`. -/
theorem lemma1 (G : SimpleGraph V) (S : Finset V) :
    ∃ x y, LPFeasible G x y ∧ lpValue G x = density G S := by
  exact ⟨_, _, by simpa [lpValue_eq_weighted, density_eq_weighted] using
    Weighted.lemma1 G (fun _ => 1) S⟩

/-- **Lemma 2** (`lem:2`). Given a feasible solution `(x, y)` of the linear program with value `v`,
there is a set `S`, of the form `S(r) = {i : y_i ≥ r}`, such that `f(S) ≥ v`. -/
theorem lemma2 (h : LPFeasible G x y) :
    ∃ r > 0, lpValue G x ≤ density G (levelSet y r) := by
  simpa [lpValue_eq_weighted, density_eq_weighted] using
    Weighted.lemma2 (Weighted.isWeight_one G) h

/-- **Section 2** (`lem:2.levels`). To find the set of Lemma 2 it is enough to check the sets `S(r)`
obtained by setting `r = y_i` for every `i ∈ V`. -/
theorem lemma2_levels [Nonempty V] (h : LPFeasible G x y) :
    ∃ i, lpValue G x ≤ density G (levelSet y (y i)) := by
  simpa [lpValue_eq_weighted, density_eq_weighted] using
    Weighted.lemma2_levels (Weighted.isWeight_one G) h

/-- **Theorem 1** (`thm:1`). The maximum of `f(S)` is the value of the optimal solution of the
linear program (1)-(5). -/
theorem theorem1 (G : SimpleGraph V) :
    (∃ x y, LPOptimal G x y) ∧ ∀ x y, LPOptimal G x y → maxDensity G = lpValue G x := by
  obtain ⟨h, h'⟩ := Weighted.theorem1 (Weighted.isWeight_one G)
  simp only [lpOptimal_iff_weighted, lpValue_eq_weighted, maxDensity_eq_weighted]
  exact ⟨h, h'⟩

/-- **Theorem 1** (`thm:1.computed`). A set `S` maximizing `f(S)` can be computed from the optimal
solution of the linear program: one of the sets `S(y_i)`, for `i ∈ V`, maximizes `f`. -/
theorem theorem1_computed [Nonempty V] (h : LPOptimal G x y) :
    ∃ i, density G (levelSet y (y i)) = maxDensity G := by
  simp only [density_eq_weighted, maxDensity_eq_weighted]
  exact Weighted.theorem1_computed (Weighted.isWeight_one G) (lpOptimal_iff_weighted.1 h)

/-! ### Convex combinations of integral solutions -/

/-- The length of the set of the `r > 0` with `S(r) = S`. -/
noncomputable def levelLength (y : V → ℝ) (S : Finset V) : ℝ :=
  volume.real {r : ℝ | 0 < r ∧ levelSet y r = S}

/-- The lengths of the sets `S` with a property that `S(r)` has exactly for `r ≤ a` add up to
`a`. -/
theorem sum_levelLength {y : V → ℝ} {a : ℝ} (ha : 0 ≤ a) (p : Finset V → Prop) [DecidablePred p]
    (hp : ∀ r > 0, p (levelSet y r) ↔ r ≤ a) : ∑ S with p S, levelLength y S = a := by
  have hsub : ∀ S, p S → {r : ℝ | 0 < r ∧ levelSet y r = S} ⊆ Set.Ioc 0 a := by
    rintro _ hS r ⟨hr, rfl⟩
    exact ⟨hr, (hp r hr).1 hS⟩
  have hmeas : ∀ S, MeasurableSet {r : ℝ | 0 < r ∧ levelSet y r = S} := by
    intro S
    have : {r : ℝ | 0 < r ∧ levelSet y r = S} = Set.Ioi 0 ∩ ⋂ i, {r | r ≤ y i ↔ i ∈ S} := by
      ext r; simp [Finset.ext_iff, mem_levelSet]
    rw [this]
    refine measurableSet_Ioi.inter (.iInter fun i => ?_)
    by_cases hi : i ∈ S
    · simp only [hi, iff_true]
      exact measurableSet_Iic
    · simp only [hi, iff_false, not_le]
      exact measurableSet_Ioi
  unfold levelLength
  have hdisj : (↑(univ.filter p) : Set (Finset V)).PairwiseDisjoint
      fun S => {r : ℝ | 0 < r ∧ levelSet y r = S} := fun S _ S' _ hne =>
    Set.disjoint_left.2 fun r (hr : _ ∧ _) (hr' : _ ∧ _) => hne (hr.2.symm.trans hr'.2)
  rw [← measureReal_biUnion_finset hdisj (fun S _ => hmeas S) fun S hS =>
    ((measure_mono (hsub S (Finset.mem_filter.1 hS).2)).trans_lt (by simp)).ne]
  have : ⋃ S ∈ univ.filter p, {r : ℝ | 0 < r ∧ levelSet y r = S} = Set.Ioc 0 a := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, mem_ofPred_eq,
      exists_prop, Set.mem_Ioc]
    exact ⟨fun ⟨S, hS, hr⟩ => hsub S hS hr, fun hr => ⟨_, (hp r hr.1).2 hr.2, hr.1, rfl⟩⟩
  rw [this]
  simp [ha]

/-- **Section 2** (`sec2:convex`). An optimal solution of the linear program is a convex combination
of integral solutions, those of the proof of Lemma 1. The sets `S` that have a positive coefficient
maximize `f(S)`. -/
theorem optimal_eq_convexCombination (h : LPOptimal G x y) :
    ∃ c : Finset V → ℝ, (∀ S, 0 ≤ c S) ∧ ∑ S, c S = 1 ∧
      (∀ e ∈ G.edgeSet, x e = ∑ S, c S * setSolutionEdge G S e) ∧
      (∀ i, y i = ∑ S, c S * setSolutionVertex S i) ∧
      ∀ S, 0 < c S → density G S = maxDensity G := by
  classical
  obtain ⟨hf, -⟩ := id h
  have hval : lpValue G x = maxDensity G := ((theorem1 G).2 x y h).symm
  -- The optimal solution has `x_ij = min (y_i, y_j)`.
  have hx : ∀ e ∈ G.edgeSet, x e = edgeMin y e := by
    have hle : ∀ e ∈ inducedEdges G univ, x e ≤ edgeMin y e := fun e he =>
      hf.le_edgeMin (mem_inducedEdges.1 he).1
    have hmin : LPFeasible G (edgeMin y) y :=
      ⟨fun i j _ => ⟨min_le_left _ _, min_le_right _ _⟩, hf.sum_le,
        fun _ _ _ => edgeMin_nonneg hf.nonneg _, hf.nonneg⟩
    have := (sum_eq_sum_iff_of_le hle).1 ((sum_le_sum hle).antisymm (h.le_value _ _ hmin))
    exact fun e he => this e (mem_inducedEdges.2 ⟨he, fun _ _ => mem_univ _⟩)
  have hS : ∀ S : Finset V, 0 ≤ levelLength y S := fun S => measureReal_nonneg
  -- The coefficients of the sets.
  let c : Finset V → ℝ := fun S => if S = ∅ then 1 - ∑ i, y i else #S * levelLength y S
  have hc : ∀ S, 0 ≤ c S := fun S => by
    by_cases h0 : S = ∅
    · simpa [c, h0] using hf.sum_le
    · simpa [c, h0] using mul_nonneg (Nat.cast_nonneg _) (hS S)
  have hmul : ∀ S : Finset V, S.Nonempty → c S * (1 / #S) = levelLength y S := fun S h0 => by
    have : (#S : ℝ) ≠ 0 := by simpa using h0.ne_empty
    simp only [c, h0.ne_empty, ite_false]
    field_simp
  have hy : ∀ i, y i = ∑ S, c S * setSolutionVertex S i := fun i => by
    rw [← sum_levelLength (hf.nonneg i) (fun S => i ∈ S) fun r _ => mem_levelSet, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases hi : i ∈ S
    · simp only [setSolutionVertex, hi, ite_true, hmul S ⟨i, hi⟩]
    · simp [setSolutionVertex, hi]
  have hx' : ∀ e ∈ G.edgeSet, x e = ∑ S, c S * setSolutionEdge G S e := fun e he => by
    rw [hx e he, ← sum_levelLength (y := y) (edgeMin_nonneg hf.nonneg e)
      (fun S => e ∈ inducedEdges G S)
      fun r _ => by simp [mem_inducedEdges_levelSet, he], sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases hi : e ∈ inducedEdges G S
    · have : S.Nonempty := by
        by_contra h0
        simp [Finset.not_nonempty_iff_eq_empty.1 h0] at hi
      simp only [setSolutionEdge, hi, ite_true, hmul S this]
    · simp [setSolutionEdge, hi]
  have hsum : ∑ S, c S = 1 := by
    have h1 : ∑ i, y i = ∑ S, #S * levelLength y S := by
      calc ∑ i, y i = ∑ i, ∑ S with i ∈ S, levelLength y S := sum_congr rfl fun i _ =>
            (sum_levelLength (hf.nonneg i) (fun S => i ∈ S) fun r _ => mem_levelSet).symm
        _ = ∑ S, #S * levelLength y S := by
            simp only [sum_filter]
            rw [sum_comm]
            simp
    have h2 : ∀ S, c S = (if S = ∅ then 1 - ∑ i, y i else 0) + #S * levelLength y S := fun S => by
      by_cases h0 : S = ∅ <;> simp [c, h0]
    simp only [h2, sum_add_distrib, ← h1]
    simp
  refine ⟨c, hc, hsum, hx', hy, fun S hpos => ?_⟩
  -- The value is the average of the densities, none of which is more than the value.
  have havg : ∑ S, c S * density G S = maxDensity G := by
    have hd : ∀ S, density G S = ∑ e ∈ inducedEdges G univ, setSolutionEdge G S e := fun S => by
      have := (Weighted.lemma1 G (fun _ => 1) S).2
      rw [← lpValue_eq_weighted, ← density_eq_weighted] at this
      exact this.symm
    rw [← hval, lpValue]
    simp only [hd, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun e he => (hx' e (mem_inducedEdges.1 he).1).symm
  have hzero : ∑ S, c S * (maxDensity G - density G S) = 0 := by
    simp only [mul_sub, sum_sub_distrib, havg, ← sum_mul, hsum, one_mul, sub_self]
  have := (sum_eq_zero_iff_of_nonneg fun S _ => mul_nonneg (hc S)
    (sub_nonneg.2 (density_le_maxDensity G S))).1 hzero S (mem_univ S)
  linarith [(mul_eq_zero.1 this).resolve_left hpos.ne']

end Charikar2000
