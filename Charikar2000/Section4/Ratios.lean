module

public import Charikar2000.Section4.LinearProgram
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Factorization.Basic

/-! # The values of the ratio `|S| / |T|`

There are of the order of `n²` possible values (Sections 4 and 5), and `O(log n / ε)` values
approximate all of them within a factor `1 + ε` (Remark 1). -/

@[expose] public section

namespace Charikar2000

open Finset Set

variable (V : Type*) [Fintype V]

/-- The possible ratios are the fractions `a / b` with `1 ≤ a, b ≤ n`. -/
theorem mem_ratios_iff {c : ℝ} : c ∈ ratios V ↔
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ Fintype.card V ∧ 1 ≤ b ∧ b ≤ Fintype.card V ∧ c = a / b := by
  constructor
  · rintro ⟨S, T, hS, hT, rfl⟩
    exact ⟨#S, #T, hS.card_pos, card_le_univ S, hT.card_pos, card_le_univ T, rfl⟩
  · rintro ⟨a, b, ha, ha', hb, hb', rfl⟩
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset V)) ha'
    obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset V)) hb'
    exact ⟨S, T, card_pos.1 (by omega), card_pos.1 (by omega), by rw [hS, hT]⟩

theorem ratios_eq_image : ratios V =
    (fun p : ℕ × ℕ => (p.1 / p.2 : ℝ)) '' ↑(Finset.Icc 1 (Fintype.card V) ×ˢ
      Finset.Icc 1 (Fintype.card V)) := by
  ext c
  rw [mem_ratios_iff]
  simp only [Set.mem_image, Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc,
    Prod.exists]
  exact ⟨fun ⟨a, b, h1, h2, h3, h4, h⟩ => ⟨a, b, ⟨⟨h1, h2⟩, h3, h4⟩, h.symm⟩,
    fun ⟨a, b, ⟨⟨h1, h2⟩, h3, h4⟩, h⟩ => ⟨a, b, h1, h2, h3, h4, h.symm⟩⟩

/-- **Section 4** (`sec4:ratios`). There are `O(n²)` possible values of the ratio `|S| / |T|`. -/
theorem ncard_ratios_le : (ratios V).Finite ∧ (ratios V).ncard ≤ Fintype.card V ^ 2 := by
  rw [ratios_eq_image]
  refine ⟨(finite_toSet _).image _, (ncard_image_le (finite_toSet _)).trans ?_⟩
  rw [ncard_coe_finset, card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]

theorem sum_inv_sq_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, 1 / (k : ℝ) ^ 2 ≤ 3 / 4 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have key : 1 / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / n - 1 / (n + 1 : ℕ) := by
      push_cast
      rw [div_sub_div _ _ h.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- At least a quarter of the pairs of numbers up to `n` are coprime: at most `(n / k)²` pairs
have the common divisor `k`, and `∑ 1 / k² ≤ 3 / 4` over `k ≥ 2`. -/
theorem sq_le_four_mul_card_coprime (n : ℕ) :
    n ^ 2 ≤ 4 * #{p ∈ Finset.Ioc 0 n ×ˢ Finset.Ioc 0 n | Nat.Coprime p.1 p.2} := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp
    · decide
  have h1 : #{p ∈ Finset.Ioc 0 n ×ˢ Finset.Ioc 0 n | ¬ Nat.Coprime p.1 p.2} ≤
      ∑ k ∈ Finset.Icc 2 n, (n / k) ^ 2 := by
    have hsub : {p ∈ Finset.Ioc 0 n ×ˢ Finset.Ioc 0 n | ¬ Nat.Coprime p.1 p.2} ⊆
        (Finset.Icc 2 n).biUnion fun k =>
          {a ∈ Finset.Ioc 0 n | k ∣ a} ×ˢ {b ∈ Finset.Ioc 0 n | k ∣ b} := by
      rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at h
      obtain ⟨⟨⟨ha, ha'⟩, hb, hb'⟩, h⟩ := h
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_product, Finset.mem_filter,
        Finset.mem_Ioc]
      have hpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
      have hne : Nat.gcd a b ≠ 1 := h
      exact ⟨Nat.gcd a b, ⟨by omega, (Nat.gcd_le_left _ ha).trans ha'⟩,
        ⟨⟨ha, ha'⟩, Nat.gcd_dvd_left _ _⟩, ⟨hb, hb'⟩, Nat.gcd_dvd_right _ _⟩
    refine (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans (sum_le_sum fun k _ => ?_))
    rw [card_product, Nat.Ioc_filter_dvd_card_eq_div, sq]
  have h2 : ((∑ k ∈ Finset.Icc 2 n, (n / k) ^ 2 : ℕ) : ℝ) ≤ 3 / 4 * n ^ 2 := by
    push_cast
    calc ∑ k ∈ Finset.Icc 2 n, ((n / k : ℕ) : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Icc 2 n, (n : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) := sum_le_sum fun k _ => by
          rw [mul_one_div, ← div_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) Nat.cast_div_le 2
      _ ≤ n ^ 2 * (3 / 4 - 1 / n) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_inv_sq_le hn) (by positivity)
      _ ≤ 3 / 4 * n ^ 2 := by
          have : (0 : ℝ) ≤ n ^ 2 * (1 / n) := by positivity
          linarith
  have h3 : #{p ∈ Finset.Ioc 0 n ×ˢ Finset.Ioc 0 n | Nat.Coprime p.1 p.2} +
      #{p ∈ Finset.Ioc 0 n ×ˢ Finset.Ioc 0 n | ¬ Nat.Coprime p.1 p.2} = n ^ 2 := by
    rw [card_filter_add_card_filter_not, card_product, Nat.card_Ioc, sq, Nat.sub_zero]
  have h1' := (Nat.cast_le (α := ℝ)).2 h1
  have h3' := congrArg (Nat.cast (R := ℝ)) h3
  push_cast at h1' h3' h2
  have : (n : ℝ) ^ 2 ≤ 4 * #{p ∈ Finset.Ioc 0 n ×ˢ Finset.Ioc 0 n | Nat.Coprime p.1 p.2} := by
    linarith
  exact_mod_cast this

/-- **Remark 2** (`rem:2.ratios`). There are `Ω(n²)` possible values of the ratio `|S| / |T|`. -/
theorem le_ncard_ratios : Fintype.card V ^ 2 ≤ 4 * (ratios V).ncard := by
  refine (sq_le_four_mul_card_coprime _).trans (Nat.mul_le_mul_left 4 ?_)
  rw [← ncard_coe_finset]
  refine ncard_le_ncard_of_injOn (fun p : ℕ × ℕ => (p.1 / p.2 : ℝ)) (fun p hp => ?_) ?_
    (ncard_ratios_le V).1
  · simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Ioc, Set.mem_ofPred_eq] at hp
    exact (mem_ratios_iff V).2 ⟨p.1, p.2, hp.1.1.1, hp.1.1.2, hp.1.2.1, hp.1.2.2, rfl⟩
  · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' heq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Ioc, Set.mem_ofPred_eq] at h h'
    have hb : (b : ℝ) ≠ 0 := by exact_mod_cast h.1.2.1.ne'
    have hb' : (b' : ℝ) ≠ 0 := by exact_mod_cast h'.1.2.1.ne'
    have h1 : a * b' = a' * b := by
      have := (div_eq_div_iff hb hb').1 heq
      exact_mod_cast this
    have ha : a = a' := Nat.dvd_antisymm
      (h.2.dvd_of_dvd_mul_right (h1 ▸ Nat.dvd_mul_right a b'))
      (h'.2.dvd_of_dvd_mul_right (h1 ▸ Nat.dvd_mul_right a' b))
    subst ha
    rw [Nat.eq_of_mul_eq_mul_left h.1.1.1 h1]

/-- The values of `c` that Remarks 1 and 2 use for graphs with `n` vertices: the powers of `1 + ε`
between `1 / n` and `n`, up to rounding. -/
noncomputable def guesses (n : ℕ) (ε : ℝ) : Finset ℝ :=
  (Finset.Icc (-⌈Real.logb (1 + ε) n⌉) ⌈Real.logb (1 + ε) n⌉).image fun k : ℤ => (1 + ε) ^ k

theorem pos_of_mem_guesses {n : ℕ} {ε c : ℝ} (hε : 0 < ε) (hc : c ∈ guesses n ε) : 0 < c := by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
  exact zpow_pos (by linarith) k

/-- **Remark 1** (`rem:1.guess`). The ratio can be guessed to within a factor `1 + ε` by using only
`O(log n / ε)` values. This needs a bound on `ε`, and `n ≥ 2`. -/
theorem guesses_spec {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    #(guesses n ε) ≤ 8 * (Real.log n / ε) ∧ ∀ (V : Type*) [Fintype V], Fintype.card V = n →
      ∀ q ∈ ratios V, ∃ c ∈ guesses n ε, c ≤ (1 + ε) * q ∧ q ≤ (1 + ε) * c := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hβ : 1 < 1 + ε := by linarith
  constructor
  · have hL : 1 ≤ Real.logb (1 + ε) n := by
      rw [Real.le_logb_iff_rpow_le hβ hn0, Real.rpow_one]
      linarith
    have hcard : (#(guesses n ε) : ℝ) ≤ 2 * ⌈Real.logb (1 + ε) n⌉ + 1 := by
      have h0 : 0 ≤ ⌈Real.logb (1 + ε) n⌉ := Int.ceil_nonneg (by linarith)
      have := card_image_le (s := Finset.Icc (-⌈Real.logb (1 + ε) n⌉) ⌈Real.logb (1 + ε) n⌉)
        (f := fun k : ℤ => (1 + ε) ^ k)
      rw [Int.card_Icc] at this
      have h1 : (#(guesses n ε) : ℤ) ≤ 2 * ⌈Real.logb (1 + ε) n⌉ + 1 := by
        unfold guesses
        omega
      exact_mod_cast h1
    have hlog : 2 / 3 * ε ≤ Real.log (1 + ε) := by
      refine le_trans ?_ (Real.le_log_one_add_of_nonneg hε.le)
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
    have hL' : Real.logb (1 + ε) n ≤ 3 / 2 * (Real.log n / ε) := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos hβ)]
      calc Real.log n = 3 / 2 * (Real.log n / ε) * (2 / 3 * ε) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
    have := (Int.ceil_lt_add_one (Real.logb (1 + ε) n)).le
    linarith
  · intro V _ hV q hq
    obtain ⟨a, b, ha, ha', hb, hb', rfl⟩ := (mem_ratios_iff V).1 hq
    rw [hV] at ha' hb'
    have ha0 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb0 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have han : (a : ℝ) ≤ n := by exact_mod_cast ha'
    have hbn : (b : ℝ) ≤ n := by exact_mod_cast hb'
    have hq0 : (0 : ℝ) < a / b := by positivity
    set k := ⌈Real.logb (1 + ε) (a / b)⌉ with hk
    have h1 : (a / b : ℝ) ≤ (1 + ε) ^ k := by
      rw [← Real.rpow_intCast, ← Real.logb_le_iff_le_rpow hβ hq0]
      exact Int.le_ceil _
    have h2 : (1 + ε) ^ k ≤ (1 + ε) * (a / b) := by
      have : (k : ℝ) ≤ Real.logb (1 + ε) ((1 + ε) * (a / b)) := by
        rw [Real.logb_mul (by linarith) hq0.ne', Real.logb_self_eq_one hβ, add_comm]
        exact (Int.ceil_lt_add_one _).le
      rwa [Real.le_logb_iff_rpow_le hβ (by positivity), Real.rpow_intCast] at this
    refine ⟨(1 + ε) ^ k, Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨?_, ?_⟩), h2,
      h1.trans (le_mul_of_one_le_left (zpow_nonneg (by linarith) _) hβ.le)⟩
    · have h3 : -Real.logb (1 + ε) n ≤ Real.logb (1 + ε) (a / b) := by
        rw [← Real.logb_inv]
        refine Real.logb_le_logb_of_le hβ (by positivity) ?_
        rw [inv_eq_one_div, div_le_div_iff₀ hn0 (by linarith)]
        nlinarith
      have h4 := Int.le_ceil (Real.logb (1 + ε) n)
      have h5 := Int.le_ceil (Real.logb (1 + ε) (a / b))
      have : ((-⌈Real.logb (1 + ε) n⌉ : ℤ) : ℝ) ≤ k := by push_cast; linarith
      exact_mod_cast this
    · refine Int.ceil_le_ceil (Real.logb_le_logb_of_le hβ hq0 ?_)
      rw [div_le_iff₀ (by linarith)]
      nlinarith

variable {V}

/-- **Remark 1** (`rem:1`) for a graph with nonnegative weights. -/
theorem Weighted.remark1 [Nonempty V] {G : Digraph V} {w : V → V → ℝ} (hw : IsDirectedWeight G w)
    {ε : ℝ} (hε : 0 < ε) {C : Set ℝ} (hpos : ∀ c ∈ C, 0 < c)
    (hC : ∀ q ∈ ratios V, ∃ c ∈ C, c ≤ (1 + ε) * q ∧ q ≤ (1 + ε) * c)
    {x : ℝ → V → V → ℝ} {s t : ℝ → V → ℝ}
    (h : ∀ c ∈ C, DirectedLPOptimal G w c (x c) (s c) (t c)) :
    ∃ c ∈ C, maxDirectedDensity G w ≤ (1 + ε) * directedLPValue G w (x c) ∧
      ∃ r ∈ range (s c) ∪ range (t c), maxDirectedDensity G w ≤
        (1 + ε) * directedDensity G w (levelSet (s c) r) (levelSet (t c) r) := by
  obtain ⟨S, T, hS, hT, hST⟩ := exists_nonempty_directedDensity_eq hw
  obtain ⟨c, hc, h1, h2⟩ := hC _ ⟨S, T, hS, hT, rfl⟩
  obtain ⟨x', s', t', hf, hv⟩ := lemma5_approx hw hS hT hε.le (hpos c hc) h1 h2
  have hle : maxDirectedDensity G w ≤ (1 + ε) * directedLPValue G w (x c) := by
    rw [← hST]
    exact hv.trans (mul_le_mul_of_nonneg_left ((h c hc).le_value _ _ _ hf) (by linarith))
  obtain ⟨r, hr, hr'⟩ := lemma6_levels hw (h c hc).feasible
  exact ⟨c, hc, hle, r, hr, hle.trans (mul_le_mul_of_nonneg_left hr' (by linarith))⟩

/-- **Remark 1** (`rem:1`). If `c` ranges over values that approximate every possible ratio
`|S| / |T|` within a factor `1 + ε`, such as the values `guesses n ε`, the algorithm of Theorem 3
yields a `(1 + ε)`-approximation, both for the value and for the sets. -/
theorem remark1 [Nonempty V] {G : Digraph V} {ε : ℝ} (hε : 0 < ε) {C : Set ℝ}
    (hpos : ∀ c ∈ C, 0 < c) (hC : ∀ q ∈ ratios V, ∃ c ∈ C, c ≤ (1 + ε) * q ∧ q ≤ (1 + ε) * c)
    {x : ℝ → V → V → ℝ} {s t : ℝ → V → ℝ} (h : ∀ c ∈ C, DirectedLPOptimal G c (x c) (s c) (t c)) :
    (∀ c ∈ C, directedLPValue G (x c) ≤ maxDirectedDensity G) ∧
      ∃ c ∈ C, maxDirectedDensity G ≤ (1 + ε) * directedLPValue G (x c) ∧
        ∃ r ∈ range (s c) ∪ range (t c), maxDirectedDensity G ≤
          (1 + ε) * directedDensity G (levelSet (s c) r) (levelSet (t c) r) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨r, -, hr⟩ := lemma6 (h c hc).feasible
    exact hr.trans (directedDensity_le_maxDirectedDensity G _ _)
  simp only [directedDensity_eq_weighted, maxDirectedDensity_eq_weighted,
    directedLPValue_eq_weighted]
  exact Weighted.remark1 (Weighted.isDirectedWeight_one G) hε hpos hC fun c hc =>
    directedLPOptimal_iff_weighted.1 (h c hc)

end Charikar2000
