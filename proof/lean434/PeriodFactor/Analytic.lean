module

public import PeriodFactor.Numbers
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.NumberTheory.Niven
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit complementary beta factors of the numerical Tate period

This file works with ordinary complex numbers and Lebesgue integrals.
The product identity uses Euler reflection, and the ordering of the first
factors follows by integrating a strict inequality on the open unit interval.
Distinct complex values alone do not imply inequivalence up to units.
-/

noncomputable section
namespace PeriodFactor.Analytic

open Complex MeasureTheory Set
open scoped Real

def tau : ℂ := 2 * (π : ℂ) * I

theorem tau_ne_zero : tau ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero

/-- A symmetric algebraic integrand when the index is rational. -/
def kernel (s x : ℝ) : ℝ := (x * (1 - x)) ^ (s - 1)

theorem kernel_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (s : ℝ) : 0 < kernel s x :=
  Real.rpow_pos_of_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) _

theorem diag_eq_integral (s : ℝ) :
    betaIntegral s s = ((∫ x in (0 : ℝ)..1, kernel s x : ℝ) : ℂ) := by
  rw [betaIntegral, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr ?_
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  have hx' : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  dsimp only [kernel]
  rw [Real.mul_rpow hx.1 hx', ofReal_mul, ofReal_cpow hx.1, ofReal_cpow hx',
    ofReal_sub, ofReal_sub, ofReal_one]

theorem diag_ne_zero {s : ℂ} (hs : 0 < s.re) : betaIntegral s s ≠ 0 := by
  rw [betaIntegral_eq_Gamma_mul_div s s hs hs]
  exact div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos hs) (Gamma_ne_zero_of_re_pos hs))
    (Gamma_ne_zero_of_re_pos (by rw [add_re]; exact add_pos hs hs))

theorem kernel_integrable {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (kernel s) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
  have h := diag_ne_zero (s := (s : ℂ)) hs
  rwa [diag_eq_integral, ofReal_ne_zero] at h

/-- Comparison of unscaled real beta values, without a transcendence hypothesis. -/
theorem diag_strictAnti : StrictAntiOn (fun s : ℝ => (betaIntegral s s).re) (Ioi 0) := by
  intro s hs t ht hst
  simp only [diag_eq_integral, ofReal_re]
  rw [← sub_pos, ← intervalIntegral.integral_sub (kernel_integrable hs) (kernel_integrable ht)]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((kernel_integrable hs).sub (kernel_integrable ht)) ?_ zero_lt_one
  intro x hx
  have h0 := mul_pos hx.1 (sub_pos.mpr hx.2)
  have h1 : x * (1 - x) < 1 := by
    exact (mul_lt_of_lt_one_right hx.1 (sub_lt_self _ hx.1)).trans hx.2
  exact sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt h0 h1 (sub_lt_sub_right hst 1))

private theorem sin_pi_ne {z : ℂ} (h : 0 < z.re) (h' : 0 < (1 - z).re) :
    sin (π * z) ≠ 0 := by
  have hn := mul_ne_zero (Gamma_ne_zero_of_re_pos h) (Gamma_ne_zero_of_re_pos h')
  rw [Gamma_mul_Gamma_one_sub] at hn
  intro hz
  exact hn (by rw [hz, div_zero])

/-- Reflection at twice the argument and at the argument itself. -/
theorem complementary_beta {z : ℂ} (hz : 0 < z.re) (hz' : z.re < 1 / 2) :
    betaIntegral z z * (((1 - 2 * z) * tan (π * z) * I) *
      betaIntegral (1 - z) (1 - z)) = tau := by
  have hu : 0 < (1 - z).re := by rw [sub_re, one_re]; linarith
  have h2 : 0 < (z + z).re := by rw [add_re]; exact add_pos hz hz
  have hv : 0 < (1 - (z + z)).re := by rw [sub_re, one_re, add_re]; linarith
  have hv' := ne_zero_of_re_pos hv
  have hp := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hs := sin_pi_ne hz hu
  have hd : sin (π * (z + z)) = 2 * sin (π * z) * cos (π * z) := by
    rw [mul_add, ← two_mul, sin_two_mul]
  have hc : cos (π * z) ≠ 0 := by
    have hn := sin_pi_ne h2 hv
    rw [hd] at hn
    exact right_ne_zero_of_mul hn
  have H : betaIntegral z z * betaIntegral (1 - z) (1 - z) =
      ((π : ℂ) / sin (π * z)) ^ 2 /
      ((1 - (z + z)) * ((π : ℂ) / (2 * sin (π * z) * cos (π * z)))) := by
    rw [betaIntegral_eq_Gamma_mul_div z z hz hz,
      betaIntegral_eq_Gamma_mul_div (1 - z) (1 - z) hu hu, div_mul_div_comm,
      show 1 - z + (1 - z) = 1 - (z + z) + 1 by ring,
      Gamma_add_one _ hv', mul_mul_mul_comm (Gamma z), Gamma_mul_Gamma_one_sub,
      ← sq, mul_left_comm (Gamma (z + z)), Gamma_mul_Gamma_one_sub, hd]
  rw [mul_left_comm (betaIntegral z z), H, tan_eq_sin_div_cos, tau, two_mul z]
  generalize (1 - (z + z)) = d at hv' ⊢
  field_simp [hv', hs, hc, hp]

/-- The algebraic multiplier compensating for the complementary exponents. -/
def coefficient (q : ℚ) : ℂ := (1 - 2 * (q : ℂ)) * tan (π * q) * I

theorem coefficient_algebraic (q : ℚ) : IsAlgebraic ℚ (coefficient q) := by
  have ht : IsAlgebraic ℚ (tan ((q : ℂ) * π)) :=
    (Complex.isAlgebraic_tan_rat_mul_pi q).extendScalars (Int.cast_injective (α := ℚ))
  have hr : IsAlgebraic ℚ (1 - 2 * (q : ℂ)) := by
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat]
      using (isAlgebraic_rat ℚ (A := ℂ) (1 - 2 * q))
  rw [coefficient, mul_comm (π : ℂ)]
  exact (hr.mul ht).mul (Complex.isIntegral_I ℚ).isAlgebraic

def first (q : ℚ) : ℂ := betaIntegral q q

def second (q : ℚ) : ℂ := coefficient q * first (1 - q)

theorem product_eq_tau {q : ℚ} (hq : 0 < q) (hq' : q < 1 / 2) :
    first q * second q = tau := by
  simp only [first, second, coefficient, Rat.cast_sub, Rat.cast_one]
  apply complementary_beta
  · rw [ratCast_re]; exact_mod_cast hq
  · rw [ratCast_re]; simpa using (show (q : ℝ) < ((1 / 2 : ℚ) : ℝ) from Rat.cast_lt.mpr hq')

theorem distinct_first {p q : ℚ} (hp : 0 < p) (hpq : p < q) :
    (first q).re < (first p).re := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  simpa only [first, Complex.ofReal_ratCast] using
    diag_strictAnti (show (p : ℝ) ∈ Ioi 0 from hp')
      (show (q : ℝ) ∈ Ioi 0 from hp'.trans hpq') hpq'

/-- The integrand is the positive root of a polynomial equation on the open interval. -/
theorem kernel_equation {q : ℚ} (hq : q < 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    kernel q x ^ (1 - q).den * (x * (1 - x)) ^ (1 - q).num.toNat = 1 := by
  let r := 1 - q
  have hr : 0 ≤ r.num := Rat.num_nonneg.mpr (sub_nonneg.mpr hq.le)
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hn : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hr]
  have hqeq : ((q : ℝ) - 1) * r.den + r.num.toNat = 0 := by
    rw [hn, show (q : ℝ) - 1 = -(r : ℝ) by dsimp [r]; push_cast; ring, Rat.cast_def]
    field_simp
    ring
  have hp := mul_pos hx.1 (sub_pos.mpr hx.2)
  rw [kernel, ← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_natCast,
    ← Real.rpow_add hp, hqeq, Real.rpow_zero]


/-! ## Divisibility in the effective numerical period ring -/

open Numbers (P)

theorem first_mem {q : ℚ} (hq : 0 < q) (hq' : q < 1) : first q ∈ P := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  change betaIntegral ((q : ℝ) : ℂ) ((q : ℝ) : ℂ) ∈ P
  rw [diag_eq_integral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine Numbers.root_mem
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (kernel_integrable hqr))
    (fun _ hx => (kernel_pos hx _).le) (1 - q).num.toNat (1 - q).den (1 - q).den_pos ?_
  exact fun _ hx => kernel_equation hq' hx

theorem second_mem {q : ℚ} (hq : 0 < q) (hq' : q < 1) : second q ∈ P :=
  P.mul_mem (Numbers.algebraic_mem (coefficient_algebraic q))
    (first_mem (sub_pos.mpr hq') (sub_lt_self _ hq))

/-- Both entries are elements of the effective period ring. -/
def leftP (q : ℚ) (hq : 0 < q) (hq' : q < 1 / 2) : P :=
  ⟨first q, first_mem hq (by linarith)⟩

def rightP (q : ℚ) (hq : 0 < q) (hq' : q < 1 / 2) : P :=
  ⟨second q, second_mem hq (by linarith)⟩

theorem complementary_periods {q : ℚ} (hq : 0 < q) (hq' : q < 1 / 2) :
    leftP q hq hq' * rightP q hq hq' = Numbers.tau :=
  Subtype.ext (product_eq_tau hq hq')

theorem factors_ne_zero {q : ℚ} (hq : 0 < q) (hq' : q < 1 / 2) :
    leftP q hq hq' ≠ 0 ∧ rightP q hq hq' ≠ 0 := by
  have h := (complementary_periods hq hq').trans_ne Numbers.tau_ne_zero
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

/-- Infinitely many distinct beta values divide the numerical Tate period.
This statement does not compare their associate classes. -/
theorem infinite_beta_divisors :
    {z : P | z ∣ Numbers.tau ∧ ∃ q : ℚ, 0 < q ∧ q < 1 / 2 ∧ (z : ℂ) = first q}.Infinite := by
  let Q : ℕ → ℚ := fun n => 1 / ((n : ℚ) + 3)
  have hp (n : ℕ) : 0 < Q n := by unfold Q; positivity
  have hl (n : ℕ) : Q n < 1 / 2 := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    linarith [Nat.cast_nonneg (α := ℚ) n]
  have ha : StrictAnti Q := by
    intro i j hij
    exact one_div_lt_one_div_of_lt (by positivity) (add_lt_add_left (by exact_mod_cast hij) _)
  let b (n : ℕ) := leftP (Q n) (hp n) (hl n)
  have hm : StrictMono (fun n => ((b n : P) : ℂ).re) := by
    intro i j hij
    exact distinct_first (hp j) (ha hij)
  have hi : Function.Injective b := by
    intro i j hij
    apply hm.injective
    simp only [hij]
  apply (Set.infinite_range_of_injective hi).mono
  rintro z ⟨n, rfl⟩
  exact ⟨⟨rightP _ (hp n) (hl n), (complementary_periods (hp n) (hl n)).symm⟩,
    Q n, hp n, hl n, rfl⟩


/-- The quarter-argument specialization. Here `first q` is B(q,q). -/
theorem quarter_beta : first (1 / 4) * (I / 2 * first (3 / 4)) = tau := by
  have hc : coefficient (1 / 4) = I / 2 := by
    rw [coefficient, show (π : ℂ) * ((1 / 4 : ℚ) : ℂ) = ((π / 4 : ℝ) : ℂ) by
      push_cast; ring, ← ofReal_tan, Real.tan_pi_div_four]
    push_cast
    ring
  simpa only [second, hc, show (1 : ℚ) - 1 / 4 = 3 / 4 by norm_num] using
    product_eq_tau (q := 1 / 4) (by norm_num) (by norm_num)

/-- The third-argument specialization, with a different first factor. -/
theorem third_beta :
    first (1 / 3) * (((Real.sqrt 3 : ℂ) * I / 3) * first (2 / 3)) = tau := by
  have hc : coefficient (1 / 3) = (Real.sqrt 3 : ℂ) * I / 3 := by
    rw [coefficient, show (π : ℂ) * ((1 / 3 : ℚ) : ℂ) = ((π / 3 : ℝ) : ℂ) by
      push_cast; ring, ← ofReal_tan, Real.tan_pi_div_three]
    push_cast
    ring
  simpa only [second, hc, show (1 : ℚ) - 1 / 3 = 2 / 3 by norm_num] using
    product_eq_tau (q := 1 / 3) (by norm_num) (by norm_num)

end PeriodFactor.Analytic
