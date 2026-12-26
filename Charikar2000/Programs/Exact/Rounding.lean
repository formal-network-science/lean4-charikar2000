module

public import Charikar2000.Programs.Exact.Loads
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Positivity

/-! # The level sets of balanced loads

The copies of the edges, `K` for each one, are balanced when no edge has a copy at an end whose load
exceeds that of the other end by more than `n + 1`. For the weights `a = |S|` and `b = |T|`, some
level sets of balanced loads are at least as dense as `S` and `T`, if `K` is large enough. The
threshold is a load `r` such that no load is slightly less than `r`: then all copies of an edge that
leaves the pair of the level sets are assigned to its end outside. The density of the level sets is
at least that of `S` and `T` up to an error of the order of `1 / K`, by the argument of Lemma 7 of
the paper for the latter, and the squares of two different densities are not that close. -/

@[expose] public section

namespace Charikar2000.Exact

open Finset

variable {u v x y : ℕ → ℕ} {n m a b K : ℕ}

/-- The number of edges that go from `S` to `T`. -/
def edgeCount (u v : ℕ → ℕ) (m : ℕ) (S T : Finset ℕ) : ℕ := #{k ∈ range m | u k ∈ S ∧ v k ∈ T}

/-- The square of the density of `S` and `T`, `|E(S, T)|² / (|S||T|)`. -/
noncomputable def sqDensity (u v : ℕ → ℕ) (m : ℕ) (S T : Finset ℕ) : ℝ :=
  (edgeCount u v m S T : ℝ) * edgeCount u v m S T / (#S * #T)

theorem sqDensity_nonneg (u v : ℕ → ℕ) (m : ℕ) (S T : Finset ℕ) : 0 ≤ sqDensity u v m S T := by
  unfold sqDensity
  positivity

/-- In a finite set of numbers there is an element `r` such that no element is in the interval
`[r - g, r)`, and the other elements exceed `r` by at most `g` times their number. -/
theorem exists_gap (F : Finset ℕ) (hF : F.Nonempty) (g : ℕ) :
    ∃ r ∈ F, (∀ l ∈ F, l < r → l + g < r) ∧ ∀ l ∈ F, l ≤ r + g * #F := by
  classical
  have hex : ∃ r, r ∈ F ∧ ∀ l ∈ F, l ≤ r + g * #{l ∈ F | r < l} :=
    ⟨F.max' hF, F.max'_mem hF, fun l hl => Nat.le_add_right_of_le (F.le_max' l hl)⟩
  obtain ⟨hr, hr'⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hr, fun l hl hlr => ?_, fun l hl => (hr' l hl).trans ?_⟩
  · by_contra h
    refine Nat.find_min hex hlr ⟨hl, fun l' hl' => (hr' l' hl').trans ?_⟩
    have hcard : #{l' ∈ F | Nat.find hex < l'} + 1 ≤ #{l' ∈ F | l < l'} := by
      refine Nat.succ_le_of_lt (card_lt_card ?_)
      refine (ssubset_iff_of_subset fun l' hl' => ?_).2 ⟨Nat.find hex, ?_, ?_⟩
      · simp only [mem_filter] at hl' ⊢
        exact ⟨hl'.1, hlr.trans hl'.2⟩
      · exact mem_filter.2 ⟨hr, hlr⟩
      · exact fun h' => lt_irrefl _ (mem_filter.1 h').2
    have := Nat.mul_le_mul_left g hcard
    rw [Nat.mul_succ] at this
    omega
  · gcongr
    exact filter_subset _ _

/-- Each copy of an edge from `S` to `T` is assigned to a vertex of `S` or to one of `T`. -/
theorem mul_edgeCount_le (hxy : ∀ k < m, x k + y k = K) (S T : Finset ℕ) :
    K * edgeCount u v m S T ≤ ∑ i ∈ S, load u x m i + ∑ j ∈ T, load v y m j := by
  rw [sum_load, sum_load, ← sum_add_distrib, edgeCount, card_filter, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have := hxy k (mem_range.1 hk)
  by_cases h : u k ∈ S <;> by_cases h' : v k ∈ T <;> simp [h, h', this]

/-- When the edges that leave the pair `S, T` are assigned to their ends outside, the vertices of `S`
and of `T` only get copies of the edges from `S` to `T`. -/
theorem le_mul_edgeCount (hxy : ∀ k < m, x k + y k = K) {S T : Finset ℕ}
    (h₁ : ∀ k < m, u k ∈ S → v k ∉ T → x k = 0) (h₂ : ∀ k < m, v k ∈ T → u k ∉ S → y k = 0) :
    ∑ i ∈ S, load u x m i + ∑ j ∈ T, load v y m j ≤ K * edgeCount u v m S T := by
  rw [sum_load, sum_load, ← sum_add_distrib, edgeCount, card_filter, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk := mem_range.1 hk
  have := hxy k hk
  by_cases h : u k ∈ S <;> by_cases h' : v k ∈ T <;> simp [h, h', this]
  exacts [h₁ k hk h h', h₂ k hk h' h]

/-- The arithmetic of the comparison of the two densities: `e₀` edges between sets of sizes `a` and
`b`, against `e` edges between level sets of sizes `s` and `t`. -/
private theorem compare {n a b K e₀ e s t r : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : s ≤ n)
    (ht : t ≤ n) (hn : 0 < n) (hK : 32 * (n + 1) ^ 7 ≤ K)
    (upper : K * e₀ ≤ 2 * (r + 2 * n * (n + 1)))
    (lower : (b * s + a * t) * r ≤ a * b * (K * e)) (hr : r ≤ n ^ 3 * K) :
    e₀ * e₀ * (s * t) ≤ e * e * (a * b) := by
  by_contra! h
  have hab : 0 < a * b := Nat.mul_pos ha hb
  set M := r + 2 * n * (n + 1) with hM
  -- the lower bound, squared
  have h1 : 4 * (s * t) * r ^ 2 ≤ a * b * (K * e) ^ 2 := by
    refine Nat.le_of_mul_le_mul_left ?_ hab
    calc a * b * (4 * (s * t) * r ^ 2) = 4 * (b * s) * (a * t) * r ^ 2 := by ring
      _ ≤ (b * s + a * t) ^ 2 * r ^ 2 := by
        gcongr
        exact four_mul_le_pow_two_add _ _
      _ = ((b * s + a * t) * r) ^ 2 := by ring
      _ ≤ (a * b * (K * e)) ^ 2 := by gcongr
      _ = a * b * (a * b * (K * e) ^ 2) := by ring
  -- the upper bound, squared
  have h2 : (K * e₀) ^ 2 * (s * t) ≤ 4 * M ^ 2 * (s * t) := by
    calc (K * e₀) ^ 2 * (s * t) ≤ (2 * M) ^ 2 * (s * t) := by gcongr
      _ = _ := by ring
  have h3 : K ^ 2 * (e * e * (a * b) + 1) ≤ K ^ 2 * (e₀ * e₀ * (s * t)) := by gcongr; exact h
  have hst : s * t ≤ n * n := Nat.mul_le_mul hs ht
  have h4 : K ^ 2 ≤ 4 * (n * n) * (2 * n * (n + 1) * (2 * r + 2 * n * (n + 1))) := by
    have : K ^ 2 ≤ 4 * (s * t) * (2 * n * (n + 1) * (2 * r + 2 * n * (n + 1))) := by
      rw [hM] at h2
      nlinarith
    refine this.trans ?_
    gcongr
  have h5 : n + 1 ≤ K := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ 7 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
      _ ≤ K := by omega
  have h6 : n * (n + 1) ≤ n ^ 3 * K := by
    gcongr
    exact Nat.le_self_pow (by norm_num) n
  have h6' : 2 * r + 2 * n * (n + 1) ≤ 2 * (n ^ 3 * K) + 2 * (n ^ 3 * K) := by linarith
  have h7 : K * K ≤ 32 * n ^ 6 * (n + 1) * K := by
    calc K * K = K ^ 2 := (sq K).symm
      _ ≤ _ := h4
      _ ≤ 4 * (n * n) * (2 * n * (n + 1) * (2 * (n ^ 3 * K) + 2 * (n ^ 3 * K))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h6')
      _ = _ := by ring
  have hK0 : 0 < K := (Nat.succ_pos n).trans_le h5
  have h8 := Nat.le_of_mul_le_mul_right h7 hK0
  have h9 : n ^ 6 * (n + 1) < (n + 1) ^ 7 := by
    calc n ^ 6 * (n + 1) < (n + 1) ^ 6 * (n + 1) := by gcongr; omega
      _ = _ := by ring
  nlinarith

/-- For balanced loads with the weights `a = |S|` and `b = |T|`, there is a load `r` such that the
sets of the vertices of load at least `r` are at least as dense as `S` and `T`. -/
theorem exists_level (hu : ∀ k < m, u k < n) (hv : ∀ k < m, v k < n) (hm : m ≤ n ^ 2)
    (hK : 32 * (n + 1) ^ 7 ≤ K) (hxy : ∀ k < m, x k + y k = K)
    (h₁ : ∀ k < m, 0 < x k → a * load u x m (u k) ≤ b * load v y m (v k) + (n + 1))
    (h₂ : ∀ k < m, 0 < y k → b * load v y m (v k) ≤ a * load u x m (u k) + (n + 1))
    {S T : Finset ℕ} (hS : S ⊆ range n) (hT : T ⊆ range n) (hSa : #S = a) (hTb : #T = b)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ r, (∃ i < n, r = a * load u x m i ∨ r = b * load v y m i) ∧
      sqDensity u v m S T ≤ sqDensity u v m {i ∈ range n | r ≤ a * load u x m i}
        {j ∈ range n | r ≤ b * load v y m j} := by
  classical
  have han : a ≤ n := by simpa [hSa] using card_le_card hS
  have hbn : b ≤ n := by simpa [hTb] using card_le_card hT
  have hn : 0 < n := ha.trans_le han
  set A := fun i => a * load u x m i with hA
  set B := fun j => b * load v y m j with hB
  set F := (range n).image A ∪ (range n).image B with hF
  have hAF : ∀ i < n, A i ∈ F := fun i hi =>
    mem_union_left _ (mem_image_of_mem _ (mem_range.2 hi))
  have hBF : ∀ i < n, B i ∈ F := fun i hi =>
    mem_union_right _ (mem_image_of_mem _ (mem_range.2 hi))
  have hcard : #F ≤ 2 * n := by
    refine (card_union_le _ _).trans ?_
    have h1 := card_image_le (s := range n) (f := A)
    have h2 := card_image_le (s := range n) (f := B)
    rw [card_range] at h1 h2
    omega
  obtain ⟨r, hr, hgap, htop⟩ := exists_gap F ⟨_, hAF 0 hn⟩ (n + 1)
  have hr' : ∃ i < n, r = A i ∨ r = B i := by
    rcases mem_union.1 hr with h | h <;> obtain ⟨i, hi, rfl⟩ := mem_image.1 h
    exacts [⟨i, mem_range.1 hi, .inl rfl⟩, ⟨i, mem_range.1 hi, .inr rfl⟩]
  refine ⟨r, hr', ?_⟩
  set S' : Finset ℕ := {i ∈ range n | r ≤ A i} with hS'
  set T' : Finset ℕ := {j ∈ range n | r ≤ B j} with hT'
  have top : ∀ l ∈ F, l ≤ r + 2 * n * (n + 1) := fun l hl => (htop l hl).trans <| by
    have := Nat.mul_le_mul_left (n + 1) hcard
    linarith
  -- the upper bound for the density of `S` and `T`
  have upper : K * edgeCount u v m S T ≤ 2 * (r + 2 * n * (n + 1)) := by
    have h1 : a * ∑ i ∈ S, load u x m i ≤ a * (r + 2 * n * (n + 1)) := by
      have := sum_le_card_nsmul S A _ fun i hi => top _ (hAF i (mem_range.1 (hS hi)))
      rwa [hSa, smul_eq_mul, ← mul_sum] at this
    have h2 : b * ∑ j ∈ T, load v y m j ≤ b * (r + 2 * n * (n + 1)) := by
      have := sum_le_card_nsmul T B _ fun i hi => top _ (hBF i (mem_range.1 (hT hi)))
      rwa [hTb, smul_eq_mul, ← mul_sum] at this
    have := Nat.le_of_mul_le_mul_left h1 ha
    have := Nat.le_of_mul_le_mul_left h2 hb
    have := mul_edgeCount_le (u := u) (v := v) hxy S T
    omega
  rcases Nat.eq_zero_or_pos (edgeCount u v m S T) with h0 | h0
  · simp [sqDensity, h0]
    positivity
  -- the threshold is positive
  have hr0 : 0 < r := by
    have h1 : K ≤ K * edgeCount u v m S T := Nat.le_mul_of_pos_right K h0
    have h2 : n * (n + 1) ≤ (n + 1) ^ 7 := by
      calc n * (n + 1) ≤ (n + 1) * (n + 1) := by gcongr; omega
        _ = (n + 1) ^ 2 := (sq _).symm
        _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
    have h3 : 0 < (n + 1) ^ 7 := by positivity
    by_contra h
    obtain rfl : r = 0 := by omega
    nlinarith
  -- the lower bound for the density of the level sets
  have low := le_mul_edgeCount (u := u) (v := v) hxy (S := S') (T := T')
    (fun k hk h h' => by
      simp only [hS', hT', mem_filter, mem_range, not_and, not_le] at h h'
      by_contra hx
      have h1 := h₁ k hk (Nat.pos_of_ne_zero hx)
      have h2 := hgap _ (hBF _ (hv k hk)) (h' (hv k hk))
      have h3 := h.2
      simp only [hA, hB] at h2 h3
      omega)
    (fun k hk h h' => by
      simp only [hS', hT', mem_filter, mem_range, not_and, not_le] at h h'
      by_contra hy
      have h1 := h₂ k hk (Nat.pos_of_ne_zero hy)
      have h2 := hgap _ (hAF _ (hu k hk)) (h' (hu k hk))
      have h3 := h.2
      simp only [hA, hB] at h2 h3
      omega)
  have lower : (b * #S' + a * #T') * r ≤ a * b * (K * edgeCount u v m S' T') := by
    have h1 : #S' * r ≤ a * ∑ i ∈ S', load u x m i := by
      rw [mul_sum]
      exact card_nsmul_le_sum S' _ _ fun i hi => (mem_filter.1 hi).2
    have h2 : #T' * r ≤ b * ∑ j ∈ T', load v y m j := by
      rw [mul_sum]
      exact card_nsmul_le_sum T' _ _ fun i hi => (mem_filter.1 hi).2
    calc (b * #S' + a * #T') * r = b * (#S' * r) + a * (#T' * r) := by ring
      _ ≤ b * (a * ∑ i ∈ S', load u x m i) + a * (b * ∑ j ∈ T', load v y m j) := by gcongr
      _ = a * b * (∑ i ∈ S', load u x m i + ∑ j ∈ T', load v y m j) := by ring
      _ ≤ _ := by gcongr
  have hne : 0 < b * #S' + a * #T' := by
    obtain ⟨i, hi, h | h⟩ := hr'
    · have : 0 < #S' := card_pos.2 ⟨i, mem_filter.2 ⟨mem_range.2 hi, h.le⟩⟩
      positivity
    · have : 0 < #T' := card_pos.2 ⟨i, mem_filter.2 ⟨mem_range.2 hi, h.le⟩⟩
      positivity
  have he : 0 < edgeCount u v m S' T' := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, mul_zero, mul_zero] at lower
    exact absurd lower (Nat.mul_pos hne hr0).not_ge
  obtain ⟨k, hk⟩ := card_pos.1 he
  obtain ⟨-, hkS, hkT⟩ := mem_filter.1 hk
  have hs : 0 < #S' := card_pos.2 ⟨_, hkS⟩
  have ht : 0 < #T' := card_pos.2 ⟨_, hkT⟩
  have hrK : r ≤ n ^ 3 * K := by
    have hx : ∀ k < m, x k ≤ K := fun k hk => by have := hxy k hk; omega
    have hy : ∀ k < m, y k ≤ K := fun k hk => by have := hxy k hk; omega
    obtain ⟨i, hi, rfl | rfl⟩ := hr'
    · calc a * load u x m i ≤ n * (n ^ 2 * K) := by
            gcongr
            exact (load_le hx i).trans (by gcongr)
        _ = _ := by ring
    · calc b * load v y m i ≤ n * (n ^ 2 * K) := by
            gcongr
            exact (load_le hy i).trans (by gcongr)
        _ = _ := by ring
  have key := compare ha hb (by simpa using card_filter_le (range n) (fun i => r ≤ A i))
    (by simpa using card_filter_le (range n) (fun i => r ≤ B i)) hn hK upper lower hrK
  rw [sqDensity, sqDensity, hSa, hTb, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast key

end Charikar2000.Exact
