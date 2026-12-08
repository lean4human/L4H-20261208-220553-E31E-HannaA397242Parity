import Mathlib.RingTheory.PowerSeries.Exp

open PowerSeries

/-- The exponent in the defining ordinary generating function of OEIS A397242. -/
noncomputable def a397242Exponent (A : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun n =>
    if n = 0 then 0
    else if n = 1 then 1
    else ((n : ℚ) ^ 2 - 1) * coeff n A / (n : ℚ) ^ 2

/-- The exponential is formal substitution at the series with zero term in degree zero. -/
def IsA397242 (A : PowerSeries ℚ) : Prop :=
  A = (PowerSeries.exp ℚ).subst (a397242Exponent A)

/-- Hanna's first conjecture in the comments of OEIS A397242. -/
def wishpool_target_prop : Prop :=
  (∃! A : PowerSeries ℚ, IsA397242 A) ∧
    ∀ A : PowerSeries ℚ, IsA397242 A →
      ∃ a : ℕ → ℤ, (∀ n : ℕ, coeff n A = (a n : ℚ)) ∧
        ∀ n : ℕ, Odd (a n) ↔ ∃ k : ℕ, n + 1 = 2 ^ k
