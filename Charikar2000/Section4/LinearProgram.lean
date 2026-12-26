module

public import Charikar2000.Section2.LinearProgram
public import Mathlib.Topology.Order.Compact

/-! # Section 4: the exact algorithm for `d(G)`

The linear programs `LP(c)`, Lemmas 5 and 6 and Theorem 3, first for nonnegative weights and then as
the paper states them. -/

@[expose] public section

namespace Charikar2000

open Finset MeasureTheory Set

variable {V : Type*} [Fintype V] {G : Digraph V} {c : ℝ}

open scoped Classical in
/-- The variables `x_ij` of the solution of `LP(c)` in the proof of Lemma 5, for the sets `S` and
`T`: `z` for the edges of `E(S, T)`, and `0` for the others. In the lemma,
`z = √c / |S| = 1 / (√c |T|)`. -/
noncomputable def pairSolutionEdge (G : Digraph V) (S T : Finset V) (z : ℝ) (i j : V) : ℝ :=
  if (i, j) ∈ edgesBetween G S T then z else 0

open scoped Classical in
/-- The variables `s_i` and `t_j` of the solution of `LP(c)` in the proof of Lemma 5. -/
noncomputable def pairSolutionVertex (S : Finset V) (z : ℝ) (i : V) : ℝ := if i ∈ S then z else 0

/-! ### The pairs `S(r), T(r)` -/

/-- **Section 4** (`lem:6.sets`). The pairs `S(r), T(r)` are the pair of empty sets and the pairs
obtained by setting `r = s_i` and `r = t_j` for `i, j ∈ V`. -/
theorem levelSet_pair_eq_empty_or (s t : V → ℝ) (r : ℝ) :
    (levelSet s r = ∅ ∧ levelSet t r = ∅) ∨
      ∃ r' ∈ range s ∪ range t, levelSet s r = levelSet s r' ∧ levelSet t r = levelSet t r' := by
  classical
  let F : Finset ℝ := {a ∈ Finset.image s univ ∪ Finset.image t univ | r ≤ a}
  rcases F.eq_empty_or_nonempty with h | h
  · have h' : ∀ i, ¬ r ≤ s i ∧ ¬ r ≤ t i := fun i =>
      ⟨fun hi => notMem_empty (s i) (h ▸ by simp [F, hi]),
        fun hi => notMem_empty (t i) (h ▸ by simp [F, hi])⟩
    left
    constructor <;> refine eq_empty_of_forall_notMem fun i hi => ?_
    exacts [(h' i).1 (mem_levelSet.1 hi), (h' i).2 (mem_levelSet.1 hi)]
  · have hmem := F.min'_mem h
    simp only [F, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hmem
    refine .inr ⟨F.min' h, hmem.1, ?_, ?_⟩ <;> ext i <;> rw [mem_levelSet, mem_levelSet] <;>
      refine ⟨fun hi => F.min'_le _ (by simp [F, hi]), hmem.2.trans⟩

namespace Weighted

variable {w x : V → V → ℝ} {s t : V → ℝ}

/-- The solution for `S`, `T` and `z` is feasible when `|S| z ≤ √c` and `|T| z ≤ 1 / √c`, and its
value is `z` times the weight of the edges from `S` to `T`. -/
theorem pairSolution_feasible (G : Digraph V) (w : V → V → ℝ) {S T : Finset V} {z : ℝ}
    (hz : 0 ≤ z) (hS : #S * z ≤ √c) (hT : #T * z ≤ 1 / √c) :
    DirectedLPFeasible G c (pairSolutionEdge G S T z) (pairSolutionVertex S z)
      (pairSolutionVertex T z) ∧
        directedLPValue G w (pairSolutionEdge G S T z) = z * weightBetween G w S T := by
  classical
  have h0 : ∀ (S : Finset V) i, 0 ≤ pairSolutionVertex S z i := fun S i => by
    unfold pairSolutionVertex; split <;> simp [hz]
  refine ⟨⟨fun i j hij => ?_, fun i j hij => ?_, ?_, ?_, fun i j _ => ?_, h0 S, h0 T⟩, ?_⟩
  · unfold pairSolutionEdge
    split_ifs with h
    · simp [pairSolutionVertex, (mem_edgesBetween.1 h).2.1]
    · exact h0 S i
  · unfold pairSolutionEdge
    split_ifs with h
    · simp [pairSolutionVertex, (mem_edgesBetween.1 h).2.2]
    · exact h0 T j
  · simpa [pairSolutionVertex] using hS
  · simpa [pairSolutionVertex] using hT
  · unfold pairSolutionEdge; split <;> simp [hz]
  · have : ((edgesBetween G univ univ).filter fun e => e ∈ edgesBetween G S T) =
        edgesBetween G S T := by
      ext e; simp +contextual [mem_edgesBetween]
    simp only [directedLPValue, pairSolutionEdge, mul_ite, mul_zero, ← sum_filter, this,
      ← sum_mul, weightBetween, mul_comm z]

/-- **Lemma 5** (`lem:5`) for a graph with weights. -/
theorem lemma5 (G : Digraph V) (w : V → V → ℝ) (S T : Finset V) :
    ∃ x s t, DirectedLPFeasible G (#S / #T) x s t ∧
      directedLPValue G w x = directedDensity G w S T := by
  -- `z = √c / |S| = 1 / (√c |T|)`, for `c = |S| / |T|`.
  have hz : 0 ≤ 1 / √((#S : ℝ) * #T) := by positivity
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨_, _, _, pairSolution_feasible (S := ∅) (T := ∅) G w le_rfl (by simp) (by simp)
      |>.imp_right fun h => by simpa using h⟩
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact ⟨_, _, _, pairSolution_feasible (S := ∅) (T := ∅) G w le_rfl (by simp) (by simp)
      |>.imp_right fun h => by simpa using h⟩
  have hS' : (0 : ℝ) < √(#S : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hS.card_pos)
  have hT' : (0 : ℝ) < √(#T : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT.card_pos)
  have h1 : (#S : ℝ) = √(#S : ℝ) * √(#S : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  have h2 : (#T : ℝ) = √(#T : ℝ) * √(#T : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  obtain ⟨hf, hv⟩ := pairSolution_feasible (c := #S / #T) G w (S := S) (T := T) hz
    (le_of_eq (by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
      nth_rewrite 1 [h1]
      field_simp))
    (le_of_eq (by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
      nth_rewrite 1 [h2]
      field_simp))
  exact ⟨_, _, _, hf, hv.trans (by rw [directedDensity]; ring)⟩

/-- **Remark 1** (`rem:1.lemma5`). Lemma 5 modified to incorporate a factor `1 + ε`: it is enough
that `c` approximates the ratio `|S| / |T|` within the factor `1 + ε`. -/
theorem lemma5_approx (hw : IsDirectedWeight G w) {S T : Finset V} (hS : S.Nonempty)
    (hT : T.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) (h : c ≤ (1 + ε) * (#S / #T))
    (h' : #S / #T ≤ (1 + ε) * c) : ∃ x s t, DirectedLPFeasible G c x s t ∧
      directedDensity G w S T ≤ (1 + ε) * directedLPValue G w x := by
  have hS' : (0 : ℝ) < √(#S : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hS.card_pos)
  have hT' : (0 : ℝ) < √(#T : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT.card_pos)
  have h1 : (#S : ℝ) = √(#S : ℝ) * √(#S : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  have h2 : (#T : ℝ) = √(#T : ℝ) * √(#T : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  have hε1 : (1 : ℝ) ≤ √(1 + ε) := Real.one_le_sqrt.2 (by linarith)
  have hε2 : √(1 + ε) * √(1 + ε) = 1 + ε := Real.mul_self_sqrt (by linarith)
  have hc' : 0 < √c := Real.sqrt_pos.2 hc
  -- The inequalities between the square roots of `c` and of `|S| / |T|`.
  have hle : √c * √(#T : ℝ) ≤ √(1 + ε) * √(#S : ℝ) := by
    rw [← Real.sqrt_mul hc.le, ← Real.sqrt_mul (by linarith)]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) #T)
    rwa [mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hT.card_pos.ne')] at this
  have hle' : √(#S : ℝ) ≤ √(1 + ε) * √c * √(#T : ℝ) := by
    rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rwa [div_le_iff₀ (by exact_mod_cast hT.card_pos)] at h'
  have hz : 0 ≤ 1 / (√(1 + ε) * (√(#S : ℝ) * √(#T : ℝ))) := by positivity
  obtain ⟨hf, hv⟩ := pairSolution_feasible (c := c) G w (S := S) (T := T) hz
    (by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nth_rewrite 1 [h1]
      nlinarith)
    (by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hc']
      nth_rewrite 1 [h2]
      nlinarith)
  refine ⟨_, _, _, hf, ?_⟩
  have hd := directedDensity_nonneg hw S T
  have hval : 1 / (√(1 + ε) * (√(#S : ℝ) * √(#T : ℝ))) * weightBetween G w S T =
      directedDensity G w S T / √(1 + ε) := by
    rw [directedDensity, Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp
  calc directedDensity G w S T ≤ √(1 + ε) * directedDensity G w S T := le_mul_of_one_le_left hd hε1
    _ = √(1 + ε) * √(1 + ε) * (directedDensity G w S T / √(1 + ε)) := by field_simp
    _ = _ := by rw [hv, hval, hε2]

/-- `E(r)`, the edges `ij` with `r ≤ min (s_i, t_j)`, is the set of the edges from `S(r)` to
`T(r)`. -/
theorem weightBetween_levelSet (G : Digraph V) (w : V → V → ℝ) (s t : V → ℝ) (r : ℝ) :
    weightBetween G w (levelSet s r) (levelSet t r) =
      ∑ e ∈ edgesBetween G univ univ, w e.1 e.2 * levelIndicator (min (s e.1) (t e.2)) r := by
  classical
  simp only [levelIndicator_eq, mul_ite, mul_one, mul_zero, ← sum_filter]
  exact sum_congr (Finset.ext fun e => by simp [mem_edgesBetween, mem_levelSet]) fun _ _ => rfl

/-- `∫_0^∞ √(|S(r)| |T(r)|) dr ≤ √(∫_0^∞ |S(r)| dr · ∫_0^∞ |T(r)| dr) ≤ 1`, by the Cauchy–Schwarz
inequality. -/
theorem integral_sqrt_card_le (h : DirectedLPFeasible G c x s t) :
    ∫ r in Ioi 0, √((#(levelSet s r) : ℝ) * #(levelSet t r)) ≤ 1 := by
  refine (integral_sqrt_mul_le (integrableOn_card_levelSet s) (integrableOn_card_levelSet t)
    (fun _ => Nat.cast_nonneg _) fun _ => Nat.cast_nonneg _).trans ?_
  rw [integral_card_levelSet h.left_nonneg, integral_card_levelSet h.right_nonneg]
  refine Real.sqrt_le_one.2 ?_
  calc (∑ i, s i) * ∑ j, t j ≤ √c * (1 / √c) :=
        mul_le_mul h.sum_left_le h.sum_right_le (sum_nonneg fun _ _ => h.right_nonneg _)
          (Real.sqrt_nonneg _)
    _ ≤ 1 := by rw [mul_one_div]; exact div_self_le_one _

theorem integrableOn_sqrt_card (s t : V → ℝ) :
    IntegrableOn (fun r => √((#(levelSet s r) : ℝ) * #(levelSet t r))) (Ioi 0) := by
  have hs := integrableOn_card_levelSet s
  have ht := integrableOn_card_levelSet t
  refine (hs.add ht).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable (hs.1.mul ht.1))
    (.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : (0 : ℝ) ≤ #(levelSet s r) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ #(levelSet t r) := Nat.cast_nonneg _
  exact Real.sqrt_le_iff.2 ⟨add_nonneg h1 h2, by simp only [Pi.add_apply]; nlinarith⟩

/-- **Lemma 6** (`lem:6`) for a graph with nonnegative weights.

Departure from the paper: as in Lemma 2, its strict inequality needs a set of `r` of positive length
with `S(r)` and `T(r)` not empty. The proof integrates `|E(r)| ≤ v' √(|S(r)||T(r)|)`, for the
largest density `v'` of the pairs `S(r), T(r)`. -/
theorem lemma6 (hw : IsDirectedWeight G w) (h : DirectedLPFeasible G c x s t) :
    ∃ r > 0, directedLPValue G w x ≤ directedDensity G w (levelSet s r) (levelSet t r) := by
  obtain ⟨_, ⟨r, hr, rfl⟩, hmax⟩ := Set.exists_max_image
    ((fun r => (levelSet s r, levelSet t r)) '' Set.Ioi 0) (fun p => directedDensity G w p.1 p.2)
    (Set.toFinite _) ⟨_, 1, one_pos, rfl⟩
  refine ⟨r, hr, ?_⟩
  set v := directedDensity G w (levelSet s r) (levelSet t r)
  have hv : 0 ≤ v := directedDensity_nonneg hw _ _
  calc directedLPValue G w x
      ≤ ∑ e ∈ edgesBetween G univ univ, w e.1 e.2 * min (s e.1) (t e.2) :=
        sum_le_sum fun e he =>
          have he := (mem_edgesBetween.1 he).1
          mul_le_mul_of_nonneg_left (le_min (h.edge_le_left _ _ he) (h.edge_le_right _ _ he))
            (hw _ _ he)
    _ = ∫ r in Ioi 0, weightBetween G w (levelSet s r) (levelSet t r) := by
        simp_rw [weightBetween_levelSet]
        exact (integral_sum_levelIndicator _ _ fun e _ =>
          le_min (h.left_nonneg _) (h.right_nonneg _)).symm
    _ ≤ ∫ r in Ioi 0, v * √((#(levelSet s r) : ℝ) * #(levelSet t r)) := by
        refine setIntegral_mono_on ?_ ((integrableOn_sqrt_card s t).const_mul v)
          measurableSet_Ioi fun r' hr' => ?_
        · simp_rw [weightBetween_levelSet]
          exact integrableOn_sum_levelIndicator _ _ _
        · have hle : directedDensity G w (levelSet s r') (levelSet t r') ≤ v :=
            hmax (levelSet s r', levelSet t r') (mem_image_of_mem _ hr')
          rw [← directedDensity_mul_sqrt]
          exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
    _ = v * ∫ r in Ioi 0, √((#(levelSet s r) : ℝ) * #(levelSet t r)) := integral_const_mul _ _
    _ ≤ v := mul_le_of_le_one_right hv (integral_sqrt_card_le h)

/-- The linear program `LP(c)` has an optimal solution. -/
theorem exists_directedLPOptimal (hw : IsDirectedWeight G w) (c : ℝ) :
    ∃ x s t, DirectedLPOptimal G w c x s t := by
  let K : Set ((V → ℝ) × (V → ℝ)) :=
    {p | (0 ≤ p.1 ∧ ∑ i, p.1 i ≤ √c) ∧ 0 ≤ p.2 ∧ ∑ j, p.2 j ≤ 1 / √c}
  have hK : IsCompact K := by
    have hI : ∀ b : ℝ, IsCompact (Set.Icc (0 : V → ℝ) fun _ => b) := fun b => isCompact_Icc
    refine IsCompact.of_isClosed_subset ((hI √c).prod (hI (1 / √c))) ?_ ?_
    · have h1 : IsClosed {p : (V → ℝ) × (V → ℝ) | 0 ≤ p.1} :=
        isClosed_le continuous_const continuous_fst
      have h2 : IsClosed {p : (V → ℝ) × (V → ℝ) | ∑ i, p.1 i ≤ √c} :=
        isClosed_le (by fun_prop) continuous_const
      have h3 : IsClosed {p : (V → ℝ) × (V → ℝ) | 0 ≤ p.2} :=
        isClosed_le continuous_const continuous_snd
      have h4 : IsClosed {p : (V → ℝ) × (V → ℝ) | ∑ j, p.2 j ≤ 1 / √c} :=
        isClosed_le (by fun_prop) continuous_const
      exact (h1.inter h2).inter (h3.inter h4)
    · rintro p ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, fun i => (single_le_sum (fun j _ => h1 j) (Finset.mem_univ i)).trans h2⟩,
        ⟨h3, fun i => (single_le_sum (fun j _ => h3 j) (Finset.mem_univ i)).trans h4⟩⟩
  obtain ⟨p, ⟨⟨h1, h2⟩, h3, h4⟩, hmax⟩ := hK.exists_isMaxOn
    ⟨0, ⟨le_rfl, by simp⟩, le_rfl, by simp⟩
    (f := fun p : (V → ℝ) × (V → ℝ) =>
      ∑ e ∈ edgesBetween G univ univ, w e.1 e.2 * min (p.1 e.1) (p.2 e.2))
    (by fun_prop)
  refine ⟨fun i j => min (p.1 i) (p.2 j), p.1, p.2, ⟨fun _ _ _ => min_le_left _ _,
    fun _ _ _ => min_le_right _ _, h2, h4, fun i j _ => le_min (h1 i) (h3 j), h1, h3⟩,
    fun x' s' t' h' => ?_⟩
  refine le_trans (sum_le_sum fun e he => ?_)
    (hmax (a := (s', t'))
      ⟨⟨h'.left_nonneg, h'.sum_left_le⟩, h'.right_nonneg, h'.sum_right_le⟩)
  have he := (mem_edgesBetween.1 he).1
  exact mul_le_mul_of_nonneg_left (le_min (h'.edge_le_left _ _ he) (h'.edge_le_right _ _ he))
    (hw _ _ he)

/-- **Section 4** (`lem:6.levels`) for a graph with nonnegative weights: from a feasible solution of
`LP(c)`, one of the pairs `S(r), T(r)` with `r = s_i` or `r = t_j` has at least the density of its
value. -/
theorem lemma6_levels [Nonempty V] (hw : IsDirectedWeight G w) (h : DirectedLPFeasible G c x s t) :
    ∃ r ∈ range s ∪ range t,
      directedLPValue G w x ≤ directedDensity G w (levelSet s r) (levelSet t r) := by
  obtain ⟨r, -, hr⟩ := lemma6 hw h
  obtain ⟨h1, h2⟩ | ⟨r', hr', h1, h2⟩ := levelSet_pair_eq_empty_or s t r
  · rw [h1, h2, directedDensity_empty_left] at hr
    exact ⟨s (Classical.arbitrary V), .inl ⟨_, rfl⟩, hr.trans (directedDensity_nonneg hw _ _)⟩
  · exact ⟨r', hr', h1 ▸ h2 ▸ hr⟩

/-- The maximum in the definition of `d(G)` is attained by nonempty sets. -/
theorem exists_nonempty_directedDensity_eq [Nonempty V] (hw : IsDirectedWeight G w) :
    ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧
      directedDensity G w S T = maxDirectedDensity G w := by
  obtain ⟨S, T, h⟩ := exists_directedDensity_eq_maxDirectedDensity G w
  by_cases hST : S.Nonempty ∧ T.Nonempty
  · exact ⟨S, T, hST.1, hST.2, h⟩
  · have h0 : maxDirectedDensity G w = 0 := by
      rw [← h]
      rcases not_and_or.1 hST with h' | h' <;> simp [Finset.not_nonempty_iff_eq_empty.1 h']
    exact ⟨univ, univ, univ_nonempty, univ_nonempty,
      (directedDensity_le_maxDirectedDensity G w _ _).antisymm
        (h0.trans_le (directedDensity_nonneg hw _ _))⟩

/-- For some possible value `c` of the ratio, the optimal value of `LP(c)` is at least `d(G)`. -/
theorem exists_ratio_maxDirectedDensity_le [Nonempty V] (hw : IsDirectedWeight G w) :
    ∃ c ∈ ratios V, ∀ x s t, DirectedLPOptimal G w c x s t →
      maxDirectedDensity G w ≤ directedLPValue G w x := by
  obtain ⟨S, T, hS, hT, h⟩ := exists_nonempty_directedDensity_eq hw
  refine ⟨#S / #T, ⟨S, T, hS, hT, rfl⟩, fun x s t hopt => ?_⟩
  obtain ⟨x', s', t', hf, hv⟩ := lemma5 G w S T
  exact (h.symm.trans hv.symm).trans_le (hopt.le_value _ _ _ hf)

/-- **Theorem 3** (`thm:3`) for a graph with nonnegative weights. -/
theorem theorem3 [Nonempty V] (hw : IsDirectedWeight G w) {C : Set ℝ} (hC : ratios V ⊆ C) :
    IsGreatest {v | ∃ c ∈ C, ∃ x s t, DirectedLPOptimal G w c x s t ∧ v = directedLPValue G w x}
      (maxDirectedDensity G w) := by
  constructor
  · obtain ⟨c, hc, hle⟩ := exists_ratio_maxDirectedDensity_le hw
    obtain ⟨x, s, t, h⟩ := exists_directedLPOptimal hw c
    refine ⟨c, hC hc, x, s, t, h, (hle x s t h).antisymm ?_⟩
    obtain ⟨r, -, hr⟩ := lemma6 hw h.feasible
    exact hr.trans (directedDensity_le_maxDirectedDensity G w _ _)
  · rintro _ ⟨c, -, x, s, t, h, rfl⟩
    obtain ⟨r, -, hr⟩ := lemma6 hw h.feasible
    exact hr.trans (directedDensity_le_maxDirectedDensity G w _ _)

/-- **Theorem 3** (`thm:3.computed`), the second part, for a graph with nonnegative weights. -/
theorem theorem3_computed [Nonempty V] (hw : IsDirectedWeight G w) {C : Set ℝ}
    (hC : ratios V ⊆ C) {x : ℝ → V → V → ℝ} {s t : ℝ → V → ℝ}
    (h : ∀ c ∈ C, DirectedLPOptimal G w c (x c) (s c) (t c)) {c : ℝ} (hc : c ∈ C)
    (hmax : ∀ c' ∈ C, directedLPValue G w (x c') ≤ directedLPValue G w (x c)) :
    ∃ r ∈ range (s c) ∪ range (t c),
      directedDensity G w (levelSet (s c) r) (levelSet (t c) r) = maxDirectedDensity G w := by
  obtain ⟨⟨c', hc', x', s', t', h', hv⟩, -⟩ := theorem3 hw hC
  obtain ⟨r, hr, hr'⟩ := lemma6_levels hw (h c hc).feasible
  exact ⟨r, hr, (directedDensity_le_maxDirectedDensity G w _ _).antisymm
    (hv.trans_le (((h c' hc').le_value _ _ _ h'.feasible).trans ((hmax c' hc').trans hr')))⟩

end Weighted

variable {x : V → V → ℝ} {s t : V → ℝ}

/-- **Lemma 5** (`lem:5`). Consider `S, T ⊆ V` and let `c = |S| / |T|`. Then the optimal value of
`LP(c)` is at least `d(S, T)`: it has a feasible solution of value `d(S, T)`. -/
theorem lemma5 (G : Digraph V) (S T : Finset V) :
    ∃ x s t, DirectedLPFeasible G (#S / #T) x s t ∧
      directedLPValue G x = directedDensity G S T := by
  simpa [directedLPValue_eq_weighted, directedDensity_eq_weighted] using
    Weighted.lemma5 G (fun _ _ => 1) S T

/-- **Lemma 6** (`lem:6`). Given a feasible solution `(x, s, t)` of `LP(c)` with value `v`, there
are sets `S` and `T`, of the form `S(r) = {i : s_i ≥ r}` and `T(r) = {j : t_j ≥ r}`, such that
`d(S, T) ≥ v`. -/
theorem lemma6 (h : DirectedLPFeasible G c x s t) :
    ∃ r > 0, directedLPValue G x ≤ directedDensity G (levelSet s r) (levelSet t r) := by
  simpa [directedLPValue_eq_weighted, directedDensity_eq_weighted] using
    Weighted.lemma6 (Weighted.isDirectedWeight_one G) h

/-- **Section 4** (`lem:6.levels`). To find the sets of Lemma 6 it is enough to check the pairs
`S(r), T(r)` obtained by setting `r = s_i` and `r = t_j` for every `i, j ∈ V`. -/
theorem lemma6_levels [Nonempty V] (h : DirectedLPFeasible G c x s t) :
    ∃ r ∈ range s ∪ range t,
      directedLPValue G x ≤ directedDensity G (levelSet s r) (levelSet t r) := by
  simpa only [directedLPValue_eq_weighted, directedDensity_eq_weighted] using
    Weighted.lemma6_levels (Weighted.isDirectedWeight_one G) h

/-- The graph with the vertices `0, 1` and the edge from `0` to `1`. -/
def oneEdge : Digraph (Fin 2) := ⟨fun i j => i = 0 ∧ j = 1⟩

theorem two_mem_ratios : (2 : ℝ) ∈ ratios (Fin 2) :=
  ⟨univ, {0}, univ_nonempty, by simp, by simp⟩

/-- **Section 4** (`sec4:ratio-differs`). The pair of sets that the proof of Lemma 6 gives need not
satisfy `|S| / |T| = c`: for the graph with the vertices `0, 1` and the edge from `0` to `1`, and
`c = 2`, an optimal solution of `LP(c)` has no pair `S(r), T(r)` with that ratio. -/
theorem levelSet_ratio_ne : (2 : ℝ) ∈ ratios (Fin 2) ∧ ∃ x s t,
    DirectedLPOptimal oneEdge 2 x s t ∧ 0 < directedLPValue oneEdge x ∧
      ∀ r, (#(levelSet s r) : ℝ) / #(levelSet t r) ≠ 2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  let s : Fin 2 → ℝ := ![1 / √2, 0]
  let t : Fin 2 → ℝ := ![0, 1 / √2]
  have hval : ∀ x : Fin 2 → Fin 2 → ℝ, directedLPValue oneEdge x = x 0 1 := fun x => by
    rw [directedLPValue, show edgesBetween oneEdge univ univ = {(0, 1)} by
      ext ⟨i, j⟩; simp [mem_edgesBetween, oneEdge]]
    simp
  refine ⟨two_mem_ratios, fun _ _ => 1 / √2, s, t,
    ⟨⟨?_, ?_, ?_, ?_, fun _ _ _ => by positivity, ?_, ?_⟩, fun x' s' t' h => ?_⟩,
    by rw [hval]; positivity, fun r => ?_⟩
  · rintro _ _ ⟨rfl, rfl⟩; simp [s]
  · rintro _ _ ⟨rfl, rfl⟩; simp [t]
  · simp only [s, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    rw [div_le_iff₀ h2, Real.mul_self_sqrt zero_le_two]
    norm_num
  · simp [t, Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp [s]
  · intro i; fin_cases i <;> simp [t]
  · rw [hval, hval]
    exact (h.edge_le_right 0 1 ⟨rfl, rfl⟩).trans
      ((single_le_sum (fun j _ => h.right_nonneg j) (mem_univ 1)).trans h.sum_right_le)
  · have hcard : (#(levelSet s r) : ℝ) = #(levelSet t r) := by
      rw [card_levelSet, card_levelSet]
      simp [s, t, Fin.sum_univ_two, add_comm]
    rw [hcard]
    exact ((div_self_le_one _).trans_lt one_lt_two).ne

/-- The linear program `LP(c)` in the variables `x' = √c x`, `s' = s / √c`, `t' = √c t`: its data
are the numbers `0`, `1` and `c`, while those of `LP(c)` are irrational for most values of `c`. -/
structure RationalLPFeasible (G : Digraph V) (c : ℝ) (x : V → V → ℝ) (s t : V → ℝ) : Prop where
  edge_le_left : ∀ i j, G.Adj i j → x i j ≤ c * s i
  edge_le_right : ∀ i j, G.Adj i j → x i j ≤ t j
  sum_left_le : ∑ i, s i ≤ 1
  sum_right_le : ∑ j, t j ≤ 1
  edge_nonneg : ∀ i j, G.Adj i j → 0 ≤ x i j
  left_nonneg : ∀ i, 0 ≤ s i
  right_nonneg : ∀ j, 0 ≤ t j

/-- **Section 4** (`sec4:rational`). `LP(c)` is equivalent to a linear program with the data `0`,
`1` and `c`, whose value is `√c` times that of `LP(c)`, so that `d(G)` is given by linear programs
with rational data. -/
theorem directedLPFeasible_iff_rational (G : Digraph V) (hc : 0 < c) (x : V → V → ℝ)
    (s t : V → ℝ) : (DirectedLPFeasible G c x s t ↔
      RationalLPFeasible G c (fun i j => √c * x i j) (fun i => s i / √c) fun j => √c * t j) ∧
        directedLPValue G (fun i j => √c * x i j) = √c * directedLPValue G x := by
  have h : 0 < √c := Real.sqrt_pos.2 hc
  have e : ∀ a, c * (a / √c) = √c * a := fun a => by
    nth_rewrite 1 [← Real.mul_self_sqrt hc.le]
    field_simp
  refine ⟨⟨fun H => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun H => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro i j a
    rw [e]
    exact mul_le_mul_of_nonneg_left (H.1 i j a) h.le
  · exact fun i j a => mul_le_mul_of_nonneg_left (H.2 i j a) h.le
  · rw [← sum_div, div_le_one h]
    exact H.3
  · have := H.4
    rwa [← mul_sum, ← le_div_iff₀' h]
  · exact fun i j a => mul_nonneg h.le (H.5 i j a)
  · exact fun i => div_nonneg (H.6 i) h.le
  · exact fun i => mul_nonneg h.le (H.7 i)
  · intro i j a
    have := H.1 i j a
    simp only [e] at this
    exact le_of_mul_le_mul_left this h
  · exact fun i j a => le_of_mul_le_mul_left (H.2 i j a) h
  · have := H.3
    rwa [← sum_div, div_le_one h] at this
  · have := H.4
    rwa [← mul_sum, ← le_div_iff₀' h] at this
  · exact fun i j a => nonneg_of_mul_nonneg_right (H.5 i j a) h
  · exact fun i => by simpa [h.ne'] using mul_nonneg (H.6 i) h.le
  · exact fun i => nonneg_of_mul_nonneg_right (H.7 i) h
  · simp [directedLPValue, mul_sum]

/-- Each `LP(c)` has an optimal solution. -/
theorem exists_directedLPOptimal (G : Digraph V) (c : ℝ) :
    ∃ x s t, DirectedLPOptimal G c x s t := by
  simpa only [directedLPOptimal_iff_weighted] using
    Weighted.exists_directedLPOptimal (Weighted.isDirectedWeight_one G) c

/-- **Theorem 3** (`thm:3`). The maximum of `d(S, T)` is the maximum over `c` of the value of the
optimal solution to `LP(c)`. Here `c` ranges over any set `C` that contains the possible values of
the ratio `|S| / |T|`: over these values, as in the algorithm, or over all positive numbers. -/
theorem theorem3 [Nonempty V] (G : Digraph V) {C : Set ℝ} (hC : ratios V ⊆ C) :
    IsGreatest {v | ∃ c ∈ C, ∃ x s t, DirectedLPOptimal G c x s t ∧ v = directedLPValue G x}
      (maxDirectedDensity G) := by
  simpa only [directedLPOptimal_iff_weighted, directedLPValue_eq_weighted,
    maxDirectedDensity_eq_weighted] using Weighted.theorem3 (Weighted.isDirectedWeight_one G) hC

/-- **Theorem 3** (`thm:3.computed`). Sets `S, T` maximizing `d(S, T)` can be computed from the
optimal solutions to the linear programs `LP(c)`: for each `c` that maximizes the optimal value, one
of the pairs `S(r), T(r)` of the solution, with `r = s_i` or `r = t_j`, maximizes `d`. -/
theorem theorem3_computed [Nonempty V] {C : Set ℝ} (hC : ratios V ⊆ C) {x : ℝ → V → V → ℝ}
    {s t : ℝ → V → ℝ} (h : ∀ c ∈ C, DirectedLPOptimal G c (x c) (s c) (t c)) {c : ℝ} (hc : c ∈ C)
    (hmax : ∀ c' ∈ C, directedLPValue G (x c') ≤ directedLPValue G (x c)) :
    ∃ r ∈ range (s c) ∪ range (t c),
      directedDensity G (levelSet (s c) r) (levelSet (t c) r) = maxDirectedDensity G := by
  simp only [directedDensity_eq_weighted, maxDirectedDensity_eq_weighted,
    directedLPValue_eq_weighted] at hmax ⊢
  exact Weighted.theorem3_computed (Weighted.isDirectedWeight_one G) hC
    (fun c hc => directedLPOptimal_iff_weighted.1 (h c hc)) hc hmax

end Charikar2000
