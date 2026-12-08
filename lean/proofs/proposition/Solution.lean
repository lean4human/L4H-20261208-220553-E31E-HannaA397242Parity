-- trureturing-ref: 6daa4c1eb7e4b9bf2fc02d74c90caca6805d2a29
import Target
import D5.S1.Recurrence.Residue.ExponentialSquareWeightCatalanParity

open PowerSeries
open D5.S1.Recurrence.Residue.ExponentialSquareWeightCatalanParity

private theorem exponent_zero (A : PowerSeries ℚ) :
    constantCoeff (a397242Exponent A) = 0 := by
  simp [a397242Exponent]

private theorem derivative_substituted_exp (L : PowerSeries ℚ) (h : constantCoeff L = 0) :
    derivative ((PowerSeries.exp ℚ).subst L) =
      (PowerSeries.exp ℚ).subst L * derivative L := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero h), derivative_exp]

private theorem constantCoeff_substituted_exp (L : PowerSeries ℚ) (h : constantCoeff L = 0) :
    constantCoeff ((PowerSeries.exp ℚ).subst L) = 1 := by
  change MvPowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst L) = 1
  rw [constantCoeff_subst_of_constantCoeff_zero h]
  change algebraMap ℚ ℚ (constantCoeff (PowerSeries.exp ℚ)) = 1
  simp

private theorem weight_coeff (A : PowerSeries ℚ) (n : ℕ) (hn : 2 ≤ n) :
    coeff n (X * derivative (a397242Exponent A)) =
      ((n : ℚ) ^ 2 - 1) * coeff n A / n := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  rw [coeff_succ_X_mul, coeff_derivative]
  simp only [a397242Exponent, coeff_mk, ite_eq_right hn0, ite_eq_right (show j.succ ≠ 1 by omega)]
  have hj : (j.succ : ℚ) ≠ 0 := by exact_mod_cast hn0
  field_simp
  push_cast
  ring

private theorem eq_of_linear_derivative (F G W : PowerSeries ℚ)
    (h0 : constantCoeff F = constantCoeff G)
    (hF : derivative F = F * W) (hG : derivative G = G * W) : F = G := by
  have hD : derivative (F - G) = (F - G) * W := by
    rw [map_sub, hF, hG, sub_mul]
  have hz : ∀ n : ℕ, coeff n (F - G) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [coeff_zero_eq_constantCoeff_apply, h0]
      | succ n =>
        have he := congrArg (coeff n) hD
        rw [coeff_derivative, coeff_mul] at he
        have hs : ∑ p ∈ Finset.antidiagonal n,
            coeff p.1 (F - G) * coeff p.2 W = 0 := by
          apply Finset.sum_eq_zero
          intro p hp
          have hp' := Finset.mem_antidiagonal.mp hp
          rw [ih p.1 (by omega), zero_mul]
        rw [hs] at he
        exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)
  ext n
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz n)

private noncomputable def canonicalSeries : PowerSeries ℚ :=
  (mk a).map (Int.castRingHom ℚ)

private theorem canonicalSeries_coeff (n : ℕ) : coeff n canonicalSeries = (a n : ℚ) := by
  simp [canonicalSeries]

private theorem canonicalSeries_exp : IsA397242 canonicalSeries := by
  let L := a397242Exponent canonicalSeries
  have hweight : X * derivative L = M.map (Int.castRingHom ℚ) := by
    ext n
    rcases n with _ | n
    · simp [M]
    rcases n with _ | n
    · simp [L, a397242Exponent, M, coeff_succ_X_mul, coeff_derivative]
    rw [weight_coeff _ _ (by omega), coeff_M_rat _ (by omega), canonicalSeries_coeff]
  have hderivative : (derivative (R := ℤ) (mk a)).map (Int.castRingHom ℚ) =
      derivative canonicalSeries := by
    ext n
    simp [canonicalSeries, coeff_derivative]
  have hmap := congrArg (PowerSeries.map (Int.castRingHom ℚ)) log_derivative_identity.2
  have ha : (mk a).map (Int.castRingHom ℚ) = canonicalSeries := rfl
  have hdiff : X * derivative canonicalSeries = (X * derivative L) * canonicalSeries := by
    simpa only [map_mul, map_X, hderivative, ha, ← hweight] using hmap
  apply eq_of_linear_derivative _ _ (derivative L)
  · rw [constantCoeff_substituted_exp _ (exponent_zero _), ← coeff_zero_eq_constantCoeff_apply,
      canonicalSeries_coeff]
    exact_mod_cast (show a 0 = 1 by simp [a])
  · apply mul_left_cancel₀ (a := (X : PowerSeries ℚ)) X_ne_zero
    simpa only [mul_comm canonicalSeries _, ← mul_assoc] using hdiff
  · exact derivative_substituted_exp L (exponent_zero _)

private theorem series_eq_canonical (A : PowerSeries ℚ) (hA : IsA397242 A) :
    A = canonicalSeries := by
  let L := a397242Exponent A
  have he : A = (PowerSeries.exp ℚ).subst L := hA
  have h0 : coeff 0 A = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, he, constantCoeff_substituted_exp L (exponent_zero _)]
  have hd : derivative A = A * derivative L := by
    calc
      derivative A = derivative ((PowerSeries.exp ℚ).subst L) := congrArg derivative he
      _ = (PowerSeries.exp ℚ).subst L * derivative L :=
        derivative_substituted_exp L (exponent_zero _)
      _ = A * derivative L := congrArg (· * derivative L) he.symm
  have hd' : X * derivative (mk (coeff · A)) = (X * derivative L) * mk (coeff · A) := by
    have hm : mk (coeff · A) = A := by ext n; simp
    rw [hm, hd, mul_comm A, mul_assoc]
  have hc := generating_unique (coeff · A) (X * derivative L) h0
    (by simp) (by simp [L, a397242Exponent, coeff_succ_X_mul, coeff_derivative])
    (weight_coeff A) hd'
  ext n
  exact (hc n).trans (canonicalSeries_coeff n).symm

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨canonicalSeries, canonicalSeries_exp, series_eq_canonical⟩, ?_⟩
  intro A hA
  rw [series_eq_canonical A hA]
  exact ⟨a, canonicalSeries_coeff, hanna_conjecture⟩
