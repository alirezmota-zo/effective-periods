import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A complementary pair of moments on the lemniscate and higher-degree curves

Substitution by the power map on the open interval avoids any pointwise
regularity assumption at the two endpoints. The real beta integral gives
an exact evaluation for all positive powers in the denominator. For even
powers, the gamma arguments separated by one half cancel in pairs.
-/
noncomputable section
namespace PeriodFactor.Numbers
open MeasureTheory Set
open scoped Real

theorem radical_beta_integral {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ x in (0:ℝ)..1, x ^ (s-1) * (1-x) ^ (t-1)) =
      Real.Gamma s * Real.Gamma t / Real.Gamma (s+t) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div,Complex.ofReal_mul,← Complex.Gamma_ofReal,← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal,Complex.ofReal_add,
    ← Complex.betaIntegral_eq_Gamma_mul_div _ _ hs ht,Complex.betaIntegral,
    ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr ?_
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  dsimp only
  rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.1,Complex.ofReal_cpow (sub_nonneg.mpr hx.2),
    Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_one]

theorem radical_change (m : ℕ) (hm : 0 < m) (g : ℝ → ℝ) :
    (∫ x in (0:ℝ)..1, g x) =
      ∫ x in Ioo (0:ℝ) 1, ((m:ℝ)*x^(m-1))*g (x^m) := by
  have hp : StrictMonoOn (fun x : ℝ => x^m) (Icc 0 1) :=
    fun _ ha _ _ h => pow_lt_pow_left₀ h ha.1 hm.ne'
  have he : (fun x : ℝ => x^m) '' Ioo 0 1 = Ioo 0 1 := by
    have hc : Continuous (fun x : ℝ => x^m) := continuous_id.pow m
    refine Set.Subset.antisymm ?_ ?_
    · simpa [zero_pow hm.ne'] using hp.image_Ioo_subset
    · simpa [zero_pow hm.ne'] using intermediate_value_Ioo
        (zero_le_one : (0:ℝ) ≤ 1) hc.continuousOn
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f := fun x : ℝ => x^m) (f' := fun x => (m:ℝ)*x^(m-1))
    measurableSet_Ioo (fun x _ => (hasDerivAt_pow m x).hasDerivWithinAt)
    (hp.mono Ioo_subset_Icc_self).monotoneOn g
  rw [he] at h
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  exact h

theorem radical_substitution (m n : ℕ) (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ((m:ℝ)*x^(m-1)) *
        ((x^m) ^ (((n:ℝ)+1)/m-1) * (1-x^m) ^ ((1:ℝ)/2-1)) =
      (m:ℝ) * (x^n / Real.sqrt (1-x^m)) := by
  have h1 : 0 ≤ 1 - x^m := sub_nonneg.mpr (by
    simpa using (pow_lt_pow_left₀ hx.2 hx.1.le hm.ne').le)
  have hp : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have he : x^(m-1) * (x^m) ^ (((n:ℝ)+1)/m-1) = x^n := by
    rw [← Real.rpow_natCast_mul hx.1.le,← Real.rpow_natCast x (m-1),
      ← Real.rpow_add hx.1,Nat.cast_pred hm,
      show ((m:ℝ)-1)+m*(((n:ℝ)+1)/m-1) = (n:ℝ) by field_simp; ring,
      Real.rpow_natCast]
  rw [show (1:ℝ)/2-1 = -(1/2) by norm_num,Real.rpow_neg h1,← Real.sqrt_eq_rpow,
    mul_assoc,← mul_assoc (x^(m-1)),he,div_eq_mul_inv]

theorem superelliptic_beta (m n : ℕ) (hm : 0 < m) :
    (∫ x in (0:ℝ)..1, x^n / Real.sqrt (1-x^m)) =
      Real.Gamma (((n:ℝ)+1)/m) * Real.Gamma (1/2) /
        Real.Gamma (((n:ℝ)+1)/m + 1/2) / m := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [← radical_beta_integral (by positivity) (by norm_num),eq_div_iff hp.ne',
    mul_comm]
  conv_rhs => rw [radical_change m hm]
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,← integral_const_mul]
  exact (setIntegral_congr_fun measurableSet_Ioo
    (fun x hx => radical_substitution m n hm hx)).symm

theorem superelliptic_integrable (m n : ℕ) (hm : 0 < m) :
    IntervalIntegrable (fun x : ℝ => x^n / Real.sqrt (1-x^m)) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
  rw [superelliptic_beta m n hm]
  positivity

theorem radical_pair {q : ℝ} (hq : 0 < q) :
    Real.Gamma q * Real.Gamma (1/2) / Real.Gamma (q+1/2) *
      (Real.Gamma (q+1/2) * Real.Gamma (1/2) / Real.Gamma (q+1/2+1/2)) = π / q := by
  have h1 := (Real.Gamma_pos_of_pos hq).ne'
  have h2 := (Real.Gamma_pos_of_pos (show 0 < q+1/2 by positivity)).ne'
  rw [show q + 1/2 + 1/2 = q + 1 by ring, Real.Gamma_add_one hq.ne',
    div_mul_div_comm,mul_mul_mul_comm,← sq,Real.Gamma_one_half_eq,Real.sq_sqrt Real.pi_pos.le]
  field_simp

/-- The exponent shift d advances the beta argument by precisely one half. -/
theorem superelliptic_product (d n : ℕ) (hd : 0 < d) :
    (∫ x in (0:ℝ)..1, x^n / Real.sqrt (1-x^(2*d))) *
      (∫ x in (0:ℝ)..1, x^(n+d) / Real.sqrt (1-x^(2*d))) =
    π / (2 * (d:ℝ) * (n+1)) := by
  have h : 0 < 2*d := by omega
  have he : ((n:ℝ)+d+1)/(2*d) = ((n:ℝ)+1)/(2*d)+1/2 := by field_simp; ring
  rw [superelliptic_beta _ _ h,superelliptic_beta _ _ h,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,he,div_mul_div_comm,radical_pair (by positivity)]
  field_simp

theorem lemniscate_integrable (n : ℕ) :
    IntervalIntegrable (fun x : ℝ => x^n / Real.sqrt (1-x^4)) volume 0 1 :=
  superelliptic_integrable 4 n (by decide)

theorem lemniscate_product_zero :
    (∫ x in (0:ℝ)..1, x^0 / Real.sqrt (1-x^4)) *
      (∫ x in (0:ℝ)..1, x^2 / Real.sqrt (1-x^4)) = π / 4 := by
  convert superelliptic_product 2 0 (by decide) using 1
  norm_num

theorem lemniscate_product :
    (∫ x in (0:ℝ)..1, 1 / Real.sqrt (1-x^4)) *
      (∫ x in (0:ℝ)..1, x^2 / Real.sqrt (1-x^4)) = π / 4 := by
  simpa only [pow_zero] using lemniscate_product_zero

end PeriodFactor.Numbers
