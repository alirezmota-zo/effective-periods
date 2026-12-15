import PeriodFactor.Numbers

/-!
# Real lemniscatic moments as rational semialgebraic volumes

On the open unit interval, the subgraph of xⁿ / √(1 − xᵐ) above the
horizontal axis has the polynomial description y² (1 − xᵐ) < (xⁿ)².
The interval endpoint where the denominator vanishes has measure zero.
-/
namespace PeriodFactor.Numbers
open Set MeasureTheory MvPolynomial

theorem radical_moment_mem (n m : ℕ) (hm : m ≠ 0)
    (hi : IntervalIntegrable (fun x : ℝ => x^n / Real.sqrt (1-x^m)) volume 0 1) :
    ((∫ x in (0 : ℝ)..1, x^n / Real.sqrt (1-x^m) : ℝ) : ℂ) ∈ P := by
  let f := fun x : ℝ => x^n / Real.sqrt (1-x^m)
  let s := regionBetween (0 : ℝ → ℝ) f (Ioo 0 1)
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have hf : IntegrableOn f (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi
  have hpos (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ f x :=
    div_nonneg (pow_nonneg hx.1.le _) (Real.sqrt_nonneg _)
  have hs : Semi 2 (e ⁻¹' s) := by
    let p : MvPolynomial (Fin 2) ℚ := X 1 ^ 2 * (1 - X 0 ^ m)
    let q : MvPolynomial (Fin 2) ℚ := (X 0 ^ n)^2
    have hpoly := ((Semi.lt (n := 2) 0 (X 0)).inter (Semi.lt (X 0) 1)).inter
      ((Semi.lt 0 (X 1)).inter (Semi.lt p q))
    simp only [p,q,map_pow,map_mul,map_zero,map_one,map_sub,aeval_X] at hpoly
    refine Eq.mpr (congrArg (Semi 2) ?_) hpoly
    ext x
    change (x 0 ∈ Ioo (0 : ℝ) 1 ∧ 0 < x 1 ∧ x 1 < x 0 ^ n / Real.sqrt (1 - x 0 ^ m)) ↔
      (x 0 ∈ Ioo (0 : ℝ) 1 ∧ 0 < x 1 ∧ x 1 ^ 2 * (1 - x 0 ^ m) < (x 0 ^ n)^2)
    apply and_congr_right
    intro hx
    apply and_congr_right
    intro hy
    have hp : 0 < 1 - x 0 ^ m := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 hm)
    have hr := Real.sqrt_pos.mpr hp
    rw [lt_div_iff₀ hr,← pow_lt_pow_iff_left₀ (mul_pos hy hr).le
      (pow_nonneg hx.1.le n) two_ne_zero,mul_pow,Real.sq_sqrt hp.le]
  have hvol : volume (e ⁻¹' s) = ENNReal.ofReal (∫ x in Ioo 0 1, f x) := by
    rw [(volume_preserving_finTwoArrow ℝ).measure_preimage_equiv s]
    have h := volume_regionBetween_eq_integral (f := (0 : ℝ → ℝ))
      (by exact integrableOn_zero) hf measurableSet_Ioo hpos
    simpa only [sub_zero] using! h
  have hmem := volume_mem hs (by rw [hvol]; exact ENNReal.ofReal_ne_top)
  rw [measureReal_def,hvol,ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo hpos)]
    at hmem
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  exact hmem

theorem lemniscate_integral_mem (n : ℕ)
    (hi : IntervalIntegrable (fun x : ℝ => x^n / Real.sqrt (1-x^4)) volume 0 1) :
    ((∫ x in (0 : ℝ)..1, x^n / Real.sqrt (1-x^4) : ℝ) : ℂ) ∈ P :=
  radical_moment_mem n 4 (by decide) hi

end PeriodFactor.Numbers
