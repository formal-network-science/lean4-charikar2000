module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-! # Linear programs and their duals

A linear program in the canonical form `max c ⬝ᵥ x` subject to `A *ᵥ x ≤ b` and `0 ≤ x`, its dual
`min b ⬝ᵥ y` subject to `c ≤ y ᵥ* A` and `0 ≤ y`, and weak duality. -/

@[expose] public section

open Matrix

/-- A linear program over the real numbers: maximize `c ⬝ᵥ x` subject to `A *ᵥ x ≤ b`, `0 ≤ x`. -/
structure LinearProgram (m n : Type*) where
  A : Matrix m n ℝ
  b : m → ℝ
  c : n → ℝ

namespace LinearProgram

variable {m n : Type*} [Fintype m] [Fintype n] (P : LinearProgram m n) {x : n → ℝ} {y : m → ℝ}

/-- The constraints of the program. -/
def Feasible (x : n → ℝ) : Prop := P.A *ᵥ x ≤ P.b ∧ 0 ≤ x

/-- The objective of the program. -/
def value (x : n → ℝ) : ℝ := P.c ⬝ᵥ x

/-- The constraints of the dual program: minimize `b ⬝ᵥ y` subject to `c ≤ y ᵥ* A`, `0 ≤ y`. -/
def DualFeasible (y : m → ℝ) : Prop := P.c ≤ y ᵥ* P.A ∧ 0 ≤ y

/-- The objective of the dual program. -/
def dualValue (y : m → ℝ) : ℝ := P.b ⬝ᵥ y

variable {P}

/-- Weak duality: the value of a dual solution bounds that of every solution. -/
theorem value_le_dualValue (hx : P.Feasible x) (hy : P.DualFeasible y) :
    P.value x ≤ P.dualValue y :=
  calc P.c ⬝ᵥ x ≤ (y ᵥ* P.A) ⬝ᵥ x :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy.1 i) (hx.2 i)
    _ = y ⬝ᵥ (P.A *ᵥ x) := (dotProduct_mulVec y P.A x).symm
    _ ≤ y ⬝ᵥ P.b :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx.1 i) (hy.2 i)
    _ = P.b ⬝ᵥ y := dotProduct_comm ..

end LinearProgram
