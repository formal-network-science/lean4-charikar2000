module

public import Charikar2000.Programs.Exact.Balance
public import Charikar2000.Programs.Exact.Rounding

/-! # The search among the level sets

`tryLevels` computes the densities of the level sets of the loads, for each threshold that is a
load, and keeps the densest sets in the arrays `S` and `T`. -/

@[expose] public section

namespace Charikar2000.Exact

open Finset
open AlgorithmAnalysis RAM

open scoped Classical in
/-- The indices below `n` whose value is at least `r`. -/
noncomputable def level (f : ℕ → ℝ) (r : ℝ) (n : ℕ) : Finset ℕ := {i ∈ range n | r ≤ f i}

theorem mem_level {f : ℕ → ℝ} {r : ℝ} {n i : ℕ} : i ∈ level f r n ↔ i < n ∧ r ≤ f i := by
  simp [level]

open scoped Classical in
theorem card_level_succ (f : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    #(level f r (n + 1)) = #(level f r n) + if r ≤ f n then 1 else 0 := by
  rw [level, level, card_filter, card_filter, sum_range_succ]

theorem edgeCount_succ (u v : ℕ → ℕ) (m : ℕ) (S T : Finset ℕ) :
    edgeCount u v (m + 1) S T = edgeCount u v m S T + if u m ∈ S ∧ v m ∈ T then 1 else 0 := by
  rw [edgeCount, edgeCount, card_filter, card_filter, sum_range_succ]

/-- The indices below `n` that the array `a` marks with ones. -/
def markedBelow (s : Memory) (n : ℕ) (a : String) : Finset ℕ := {i ∈ range n | s.natArray a i = 1}

/-- The register `best` holds the square of the density of the sets in the arrays `S` and `T`. -/
def HoldsBest (s : Memory) (u v : ℕ → ℕ) (n m : ℕ) : Prop :=
  s.real "best" = sqDensity u v m (markedBelow s n "S") (markedBelow s n "T")

/-- A program that writes neither the best sets nor the square of their density keeps them. -/
theorem HoldsBest.frame {s s' : Memory} {u v : ℕ → ℕ} {n m : ℕ} {P : Program}
    (h : HoldsBest s u v n m) (hf : Frame P s s') (hP : "best" ∉ P.realWrites ∧
      "S" ∉ P.natArrayWrites ∧ "T" ∉ P.natArrayWrites) : HoldsBest s' u v n m := by
  rw [HoldsBest, markedBelow, markedBelow, hf.real _ hP.1, hf.natArray _ hP.2.1,
    hf.natArray _ hP.2.2]
  exact h

theorem HoldsBest.setNat {s : Memory} {u v : ℕ → ℕ} {n m : ℕ} (h : HoldsBest s u v n m)
    (i : String) (j : ℕ) : HoldsBest (s.setNat i j) u v n m := h

theorem HoldsBest.setReal {s : Memory} {u v : ℕ → ℕ} {n m : ℕ} (h : HoldsBest s u v n m)
    {x : String} (hx : "best" ≠ x) (r : ℝ) : HoldsBest (s.setReal x r) u v n m := by
  rw [HoldsBest, Memory.real_setReal, ite_eq_right hx]
  exact h

variable {s : Memory} {u v : ℕ → ℕ} {n m : ℕ} {f g : ℕ → ℝ} {r : ℝ}

/-- `countVertices` computes the sizes of the level sets. -/
theorem countVertices_spec (hn : s.nat "n" = n) (hA : s.realArray "A" = f)
    (hB : s.realArray "B" = g) (hr : s.real "r" = r) :
    Within countVertices s (6 * n + 4) fun s' =>
      s'.real "cs" = #(level f r n) ∧ s'.real "ct" = #(level g r n) := by
  apply Within.of_wp
  rw [countVertices, wp_seq, wp_setReal, wp_seq, wp_setReal]
  refine ⟨by omega, by omega, (Within.forLt (c := 4) (fun j t => t.realArray "A" = f ∧
    t.realArray "B" = g ∧ t.real "r" = r ∧ t.real "cs" = #(level f r j) ∧
      t.real "ct" = #(level g r j)) (by decide) (by simpa using hn) ?_ ?_).wp (by omega)
    fun s' _ h _ _ => ⟨h.1.2.2.2.1, h.1.2.2.2.2⟩⟩
  · simp [hA, hB, hr, level]
  · rintro j t hj hi hn ⟨hA, hB, hr, hs, ht⟩
    apply Within.of_wp
    have h1 := card_level_succ f r j
    have h2 := card_level_succ g r j
    by_cases hfj : f j < r <;> by_cases hgj : g j < r <;>
      simp [wp_cond, hi, hn, hA, hB, hr, hs, ht, h1, h2, hfj, hgj, not_lt.1, not_le.2]

/-- `countEdges` computes the number of edges between the level sets. -/
theorem countEdges_spec (hi : Input s u v n m) (hA : s.realArray "A" = f)
    (hB : s.realArray "B" = g) (hr : s.real "r" = r) :
    Within countEdges s (5 * m + 3) fun s' =>
      s'.real "ce" = edgeCount u v m (level f r n) (level g r n) := by
  apply Within.of_wp
  rw [countEdges, wp_seq, wp_setReal]
  refine ⟨by omega, (Within.forLt (c := 3) (fun j t => t.natArray "u" = u ∧ t.natArray "v" = v ∧
    t.realArray "A" = f ∧ t.realArray "B" = g ∧ t.real "r" = r ∧
      t.real "ce" = edgeCount u v j (level f r n) (level g r n)) (by decide)
    (by simpa using hi.m_eq) ?_ ?_).wp (by omega) fun s' _ h _ _ => h.1.2.2.2.2.2⟩
  · simp [hA, hB, hr, hi.u_eq, hi.v_eq, edgeCount]
  · rintro j t hj hk hm ⟨hu, hv, hA, hB, hr, he⟩
    apply Within.of_wp
    have h1 := edgeCount_succ u v j (level f r n) (level g r n)
    simp only [mem_level, hi.u_lt j hj, hi.v_lt j hj, true_and] at h1
    by_cases hfj : f (u j) < r <;> by_cases hgj : g (v j) < r <;>
      simp [wp_cond, hk, hm, hu, hv, hA, hB, hr, he, h1, hfj, hgj, not_lt.1, not_le.2]

/-- `markLevel` marks the level sets in the arrays `S` and `T`. -/
theorem markLevel_spec (hn : s.nat "n" = n) (hA : s.realArray "A" = f)
    (hB : s.realArray "B" = g) (hr : s.real "r" = r) :
    Within markLevel s (6 * n + 2) fun s' =>
      markedBelow s' n "S" = level f r n ∧ markedBelow s' n "T" = level g r n := by
  classical
  refine (Within.forLt (c := 4) (fun j t => t.realArray "A" = f ∧ t.realArray "B" = g ∧
    t.real "r" = r ∧ ∀ i < j, t.natArray "S" i = (if r ≤ f i then 1 else 0) ∧
      t.natArray "T" i = if r ≤ g i then 1 else 0) (by decide) hn ?_ ?_).mono (by omega) ?_
  · simp [hA, hB, hr]
  · rintro j t hj hi hn ⟨hA, hB, hr, h⟩
    apply Within.of_wp
    have key : ∀ (S T : ℕ → ℕ), (∀ i, S i = if i = j then (if r ≤ f j then 1 else 0) else
        t.natArray "S" i) → (∀ i, T i = if i = j then (if r ≤ g j then 1 else 0) else
        t.natArray "T" i) → ∀ i < j + 1, S i = (if r ≤ f i then 1 else 0) ∧
          T i = if r ≤ g i then 1 else 0 := by
      intro S T hS hT i hij
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
      · rw [hS, hT, ite_eq_right hij.ne, ite_eq_right hij.ne]
        exact h i hij
      · rw [hS, hT, ite_eq_left rfl, ite_eq_left rfl]
        exact ⟨rfl, rfl⟩
    by_cases hfj : f j < r <;> by_cases hgj : g j < r <;>
      simp only [wp_seq, wp_cond, wp_setNatArray, RAM.Test.Holds, RAM.RealExpr.eval,
        RAM.NatExpr.eval, hi, hA, hB, hr, hfj, hgj, Memory.realArray_setNatArray,
        Memory.real_setNatArray, Memory.nat_setNatArray, not_true_eq_false,
        not_false_eq_true, false_imp_iff, true_imp_iff, and_true, true_and] <;>
      refine ⟨by omega, by omega, by omega, by omega, hn, hA, hB, hr, key _ _ ?_ ?_⟩ <;>
      intro i <;> simp [Function.update_apply, hfj, hgj, not_lt.1, not_le.2]
  · rintro s' ⟨⟨-, -, -, h⟩, -, -⟩
    constructor <;> ext i <;> simp only [markedBelow, mem_filter, mem_range, mem_level] <;>
      refine and_congr_right fun hi => ?_
    · rw [(h i hi).1]
      split_ifs <;> simp [*]
    · rw [(h i hi).2]
      split_ifs <;> simp [*]

/-- `tryLevel` keeps the best of the level sets of `r` and of the sets found so far. -/
theorem tryLevel_spec (hi : Input s u v n m) (hbest : HoldsBest s u v n m)
    (hA : s.realArray "A" = f) (hB : s.realArray "B" = g) (hr : s.real "r" = r) :
    Within tryLevel s (12 * n + 5 * m + 12) fun s' => HoldsBest s' u v n m ∧
      s.real "best" ≤ s'.real "best" ∧
      sqDensity u v m (level f r n) (level g r n) ≤ s'.real "best" := by
  rw [show 12 * n + 5 * m + 12 = (6 * n + 4) + ((5 * m + 3) + (1 + ((6 * n + 3) + 1))) by ring]
  refine Within.seq (countVertices_spec hi.n_eq hA hB hr) fun s₁ h₁ hf₁ => ?_
  have hi₁ := hi.frame hf₁ (by decide)
  have hA₁ := (hf₁.realArray "A" (by decide)).trans hA
  have hB₁ := (hf₁.realArray "B" (by decide)).trans hB
  have hr₁ := (hf₁.real "r" (by decide)).trans hr
  refine Within.seq (countEdges_spec hi₁ hA₁ hB₁ hr₁) fun s₂ h₂ hf₂ => ?_
  have hi₂ := hi₁.frame hf₂ (by decide)
  have hA₂ := (hf₂.realArray "A" (by decide)).trans hA₁
  have hB₂ := (hf₂.realArray "B" (by decide)).trans hB₁
  have hr₂ := (hf₂.real "r" (by decide)).trans hr₁
  have hbest₂ := (hbest.frame hf₁ (by decide)).frame hf₂ (by decide)
  have hb₂ : s₂.real "best" = s.real "best" :=
    (hf₂.real _ (by decide)).trans (hf₁.real _ (by decide))
  have hcs : s₂.real "cs" = #(level f r n) := (hf₂.real _ (by decide)).trans h₁.1
  have hct : s₂.real "ct" = #(level g r n) := (hf₂.real _ (by decide)).trans h₁.2
  refine Within.seq (R := fun t => t = s₂.setReal "d" (sqDensity u v m (level f r n)
    (level g r n))) ?_ ?_
  · apply Within.of_wp
    simp [sqDensity, hcs, hct, h₂]
  rintro s₃ rfl -
  refine Within.cond (fun hlt => ?_) fun hlt => ?_
  · simp only [RAM.Test.Holds, RAM.RealExpr.eval, Memory.real_setReal] at hlt
    rw [show 6 * n + 3 = 1 + (6 * n + 2) by ring]
    refine Within.seq (R := fun t => t.real "best" = sqDensity u v m (level f r n) (level g r n) ∧
      t.nat "n" = n ∧ t.realArray "A" = f ∧ t.realArray "B" = g ∧ t.real "r" = r) ?_ ?_
    · apply Within.of_wp
      simp [hi₂.n_eq, hA₂, hB₂, hr₂]
    rintro s₄ ⟨h₄, hn₄, hA₄, hB₄, hr₄⟩ -
    refine (markLevel_spec hn₄ hA₄ hB₄ hr₄).frame.mono le_rfl ?_
    rintro s₅ ⟨⟨hS, hT⟩, hf₅⟩
    have h₅ := (hf₅.real "best" (by decide)).trans h₄
    refine ⟨by rw [HoldsBest, hS, hT, h₅], ?_, h₅.ge⟩
    rw [h₅, ← hb₂]
    simpa using hlt.le
  · simp only [RAM.Test.Holds, RAM.RealExpr.eval, Memory.real_setReal] at hlt
    apply Within.of_wp
    rw [wp_skip]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · exact hbest₂.setReal (by decide) _
    · simp [hb₂]
    · simpa using hlt

/-- `tryLevels` keeps the best of the level sets of the loads and of the sets found so far. -/
theorem tryLevels_spec (hi : Input s u v n m) (hbest : HoldsBest s u v n m)
    (hA : s.realArray "A" = f) (hB : s.realArray "B" = g) :
    Within tryLevels s ((24 * n + 10 * m + 28) * n + 2) fun s' => HoldsBest s' u v n m ∧
      s.real "best" ≤ s'.real "best" ∧ ∀ i < n, ∀ r, r = f i ∨ r = g i →
        sqDensity u v m (level f r n) (level g r n) ≤ s'.real "best" := by
  rw [show 24 * n + 10 * m + 28 = (24 * n + 10 * m + 26) + 2 by ring]
  refine (Within.forLt (fun j t => Input t u v n m ∧ HoldsBest t u v n m ∧
    t.realArray "A" = f ∧ t.realArray "B" = g ∧ s.real "best" ≤ t.real "best" ∧
      ∀ i < j, ∀ r, r = f i ∨ r = g i →
        sqDensity u v m (level f r n) (level g r n) ≤ t.real "best") (by decide) hi.n_eq ?_
    ?_).mono le_rfl fun s' h => ⟨h.1.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2⟩
  · exact ⟨hi.setNat (by decide) (by decide) _, hbest.setNat _ _, hA, hB, le_rfl, by simp⟩
  · rintro j t hj hjt - ⟨hi₀, hb₀, hA₀, hB₀, hle₀, h₀⟩
    apply Within.of_wp
    rw [wp_seq, wp_setReal, wp_seq]
    refine ⟨by omega, (tryLevel_spec (r := f j) (hi₀.setReal "r" _) (hb₀.setReal (by decide) _)
      hA₀ hB₀ (by simp [hjt, hA₀])).wp (by omega) ?_⟩
    rintro t₁ k₁ ⟨hb₁, hle₁, h₁⟩ hf₁ hk₁
    have hi₁ := (hi₀.setReal "r" _).frame hf₁ (by decide)
    have hA₁ : t₁.realArray "A" = f := (hf₁.realArray _ (by decide)).trans hA₀
    have hB₁ : t₁.realArray "B" = g := (hf₁.realArray _ (by decide)).trans hB₀
    have hj₁ : t₁.nat "j" = j := (hf₁.nat _ (by decide)).trans hjt
    replace hle₁ : t.real "best" ≤ t₁.real "best" := by simpa using hle₁
    rw [wp_seq, wp_setReal]
    refine ⟨by omega, (tryLevel_spec (r := g j) (hi₁.setReal "r" _) (hb₁.setReal (by decide) _)
      hA₁ hB₁ (by simp [hj₁, hB₁])).wp (by omega) ?_⟩
    rintro t₂ k₂ ⟨hb₂, hle₂, h₂⟩ hf₂ -
    have hi₂ := (hi₁.setReal "r" _).frame hf₂ (by decide)
    have hA₂ : t₂.realArray "A" = f := (hf₂.realArray _ (by decide)).trans hA₁
    have hB₂ : t₂.realArray "B" = g := (hf₂.realArray _ (by decide)).trans hB₁
    have hj₂ : t₂.nat "j" = j := (hf₂.nat _ (by decide)).trans hj₁
    replace hle₂ : t₁.real "best" ≤ t₂.real "best" := by simpa using hle₂
    refine ⟨hj₂, hi₂.n_eq, hi₂.setNat (by decide) (by decide) _, hb₂.setNat _ _, hA₂, hB₂,
      hle₀.trans (hle₁.trans hle₂), fun i hij r hr => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
    · exact (h₀ i hij r hr).trans (hle₁.trans hle₂)
    · rcases hr with rfl | rfl
      exacts [h₁.trans hle₂, h₂]

end Charikar2000.Exact
