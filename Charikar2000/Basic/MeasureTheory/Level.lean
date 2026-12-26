module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Integrals over the levels

For `0 ≤ a`, the indicator of `r ≤ a` has the integral `a` over the positive `r`. A nonnegative
number is thus the integral of the indicators of its levels, and a sum of such numbers that of a
step function. The Cauchy–Schwarz inequality for the square roots of two nonnegative functions. -/

@[expose] public section

open MeasureTheory Set

/-- The indicator of the levels `r ≤ a`. -/
noncomputable def levelIndicator (a r : ℝ) : ℝ := (Iic a).indicator 1 r

theorem levelIndicator_eq (a r : ℝ) : levelIndicator a r = if r ≤ a then 1 else 0 := by
  simp [levelIndicator, indicator_apply]

theorem levelIndicator_nonneg (a r : ℝ) : 0 ≤ levelIndicator a r := by
  rw [levelIndicator_eq]; split <;> norm_num

theorem measurable_levelIndicator (a : ℝ) : Measurable (levelIndicator a) :=
  measurable_one.indicator measurableSet_Iic

theorem integrableOn_levelIndicator (a : ℝ) : IntegrableOn (levelIndicator a) (Ioi 0) := by
  rw [IntegrableOn, show levelIndicator a = (Iic a).indicator 1 from rfl,
    integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic, ← IntegrableOn]
  refine integrableOn_const (C := (1 : ℝ)) ?_
  rw [inter_comm, Ioi_inter_Iic]
  simp

theorem integral_levelIndicator {a : ℝ} (ha : 0 ≤ a) :
    ∫ r in Ioi 0, levelIndicator a r = a := by
  rw [show levelIndicator a = (Iic a).indicator 1 from rfl, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic]
  simp [ha]

theorem integrableOn_sum_levelIndicator {ι : Type*} (s : Finset ι) (w a : ι → ℝ) :
    IntegrableOn (fun r => ∑ i ∈ s, w i * levelIndicator (a i) r) (Ioi 0) :=
  integrable_finsetSum _ fun i _ => (integrableOn_levelIndicator (a i)).const_mul (w i)

theorem integral_sum_levelIndicator {ι : Type*} (s : Finset ι) (w : ι → ℝ) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∫ r in Ioi 0, ∑ i ∈ s, w i * levelIndicator (a i) r = ∑ i ∈ s, w i * a i := by
  rw [integral_finsetSum _ fun i _ => (integrableOn_levelIndicator (a i)).const_mul (w i)]
  exact Finset.sum_congr rfl fun i hi => by
    rw [integral_const_mul, integral_levelIndicator (ha i hi)]

/-- The Cauchy–Schwarz inequality for the square roots of nonnegative functions. -/
theorem integral_sqrt_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hf' : ∀ r, 0 ≤ f r) (hg' : ∀ r, 0 ≤ g r) :
    ∫ r, √(f r * g r) ∂μ ≤ √((∫ r, f r ∂μ) * ∫ r, g r ∂μ) := by
  have mem : ∀ {h : α → ℝ}, Integrable h μ → (∀ r, 0 ≤ h r) → MemLp (fun r => √(h r))
      (ENNReal.ofReal 2) μ := by
    intro h hh hh'
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hh.1)]
    simpa only [Real.sq_sqrt (hh' _)] using hh
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun r => Real.sqrt_nonneg (f r)) (.of_forall fun r => Real.sqrt_nonneg (g r))
    (mem hf hf') (mem hg hg')
  simp only [Real.rpow_ofNat, Real.sq_sqrt (hf' _), Real.sq_sqrt (hg' _), ← Real.sqrt_eq_rpow]
    at key
  rw [Real.sqrt_mul (integral_nonneg hf')]
  simpa only [Real.sqrt_mul (hf' _)] using key
