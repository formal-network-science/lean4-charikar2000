module

public import Charikar2000.Section4.LinearProgram
public import Mathlib.Analysis.SpecialFunctions.Log.Base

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
  sorry

/-- **Section 4** (`sec4:ratios`). There are `O(n²)` possible values of the ratio `|S| / |T|`. -/
theorem ncard_ratios_le : (ratios V).Finite ∧ (ratios V).ncard ≤ Fintype.card V ^ 2 := by
  sorry

/-- **Remark 2** (`rem:2.ratios`). There are `Ω(n²)` possible values of the ratio `|S| / |T|`. -/
theorem le_ncard_ratios : Fintype.card V ^ 2 ≤ 4 * (ratios V).ncard := by
  sorry

/-- The values of `c` that Remarks 1 and 2 use for graphs with `n` vertices: the powers of `1 + ε`
between `1 / n` and `n`, up to rounding. -/
noncomputable def guesses (n : ℕ) (ε : ℝ) : Finset ℝ :=
  (Finset.Icc (-⌈Real.logb (1 + ε) n⌉) ⌈Real.logb (1 + ε) n⌉).image fun k : ℤ => (1 + ε) ^ k

theorem pos_of_mem_guesses {n : ℕ} {ε c : ℝ} (hε : 0 < ε) (hc : c ∈ guesses n ε) : 0 < c := by
  sorry

/-- **Remark 1** (`rem:1.guess`). The ratio can be guessed to within a factor `1 + ε` by using only
`O(log n / ε)` values. This needs a bound on `ε`, and `n ≥ 2`. -/
theorem guesses_spec {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    #(guesses n ε) ≤ 8 * (Real.log n / ε) ∧ ∀ (V : Type*) [Fintype V], Fintype.card V = n →
      ∀ q ∈ ratios V, ∃ c ∈ guesses n ε, c ≤ (1 + ε) * q ∧ q ≤ (1 + ε) * c := by
  sorry

variable {V}

/-- Remark 1 for a graph with nonnegative weights. -/
theorem Weighted.remark1 [Nonempty V] {G : Digraph V} {w : V → V → ℝ} (hw : IsDirectedWeight G w)
    {ε : ℝ} (hε : 0 < ε) {C : Set ℝ} (hpos : ∀ c ∈ C, 0 < c)
    (hC : ∀ q ∈ ratios V, ∃ c ∈ C, c ≤ (1 + ε) * q ∧ q ≤ (1 + ε) * c)
    {x : ℝ → V → V → ℝ} {s t : ℝ → V → ℝ}
    (h : ∀ c ∈ C, DirectedLPOptimal G w c (x c) (s c) (t c)) :
    ∃ c ∈ C, maxDirectedDensity G w ≤ (1 + ε) * directedLPValue G w (x c) ∧
      ∃ r ∈ range (s c) ∪ range (t c), maxDirectedDensity G w ≤
        (1 + ε) * directedDensity G w (levelSet (s c) r) (levelSet (t c) r) := by
  sorry

/-- **Remark 1** (`rem:1`). If `c` ranges over values that approximate every possible ratio
`|S| / |T|` within a factor `1 + ε`, such as the values `guesses n ε`, the algorithm of Theorem 3
yields a `(1 + ε)`-approximation, both for the value and for the sets. -/
theorem remark1 [Nonempty V] {G : Digraph V} {ε : ℝ} (hε : 0 < ε) {C : Set ℝ}
    (hpos : ∀ c ∈ C, 0 < c) (hC : ∀ q ∈ ratios V, ∃ c ∈ C, c ≤ (1 + ε) * q ∧ q ≤ (1 + ε) * c)
    {x : ℝ → V → V → ℝ} {s t : ℝ → V → ℝ} (h : ∀ c ∈ C, DirectedLPOptimal G c (x c) (s c) (t c)) :
    ∃ c ∈ C, maxDirectedDensity G ≤ (1 + ε) * directedLPValue G (x c) ∧
      ∃ r ∈ range (s c) ∪ range (t c), maxDirectedDensity G ≤
        (1 + ε) * directedDensity G (levelSet (s c) r) (levelSet (t c) r) := by
  sorry

end Charikar2000
