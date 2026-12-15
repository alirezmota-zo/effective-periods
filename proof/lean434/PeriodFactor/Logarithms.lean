module

public import PeriodFactor.Numbers
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.FieldTheory.Separable

@[expose] public section


/-!
# Logarithms of algebraic numbers as actual effective periods

Rational polynomial tests can isolate each real algebraic cut. This permits
integrating the reciprocal and arctangent kernels up to algebraic limits.
The argument of a complex number is recovered modulo integer multiples of π,
and all branches are then recovered using the kernel of the exponential.
-/
noncomputable section
namespace PeriodFactor.Numbers
open MeasureTheory Set MvPolynomial
open scoped ComplexConjugate Topology

private theorem increasing_root {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ q : Polynomial ℚ, Polynomial.aeval x q = 0 ∧
      ∃ l r : ℚ, (l : ℝ) < x ∧ x < (r : ℝ) ∧
        StrictMonoOn (fun y : ℝ ↦ Polynomial.aeval y q) (Ioo (l : ℝ) (r : ℝ)) := by
  let p := minpoly ℚ x
  have hpx : Polynomial.aeval x p = 0 := minpoly.aeval _ _
  have hder : Polynomial.aeval x (Polynomial.derivative p) ≠ 0 :=
    (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero hpx
  let q := p * Polynomial.derivative p
  have hq : 0 < Polynomial.aeval x (Polynomial.derivative q) := by
    simp only [q, Polynomial.derivative_mul, map_add, map_mul, hpx, zero_mul, add_zero]
    exact mul_self_pos.mpr hder
  have hx' : ∀ᶠ y : ℝ in 𝓝 x, 0 < Polynomial.aeval y (Polynomial.derivative q) :=
    (Polynomial.derivative q).continuous_aeval.continuousAt.eventually (lt_mem_nhds hq)
  obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ := hx'.exists_Ioo_subset
  obtain ⟨l, hal, hl⟩ := exists_rat_btwn hax
  obtain ⟨r, hr, hrb⟩ := exists_rat_btwn hxb
  refine ⟨q, by simp [q,hpx], l,r,hl,hr, ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) q.continuous_aeval.continuousOn
  intro y hy
  rw [Polynomial.deriv_aeval]
  exact hab (Ioo_subset_Ioo hal.le hrb.le (interior_subset hy))

/-- The cut at a real algebraic endpoint uses only rational polynomial tests. -/
theorem cut_mem {x : ℝ} (hx : IsAlgebraic ℚ x) : Semi 1 {v | v 0 ≤ x} := by
  obtain ⟨q, hq, l, r, hl, hr, hs⟩ := increasing_root hx
  let Q : MvPolynomial (Fin 1) ℚ := Polynomial.aeval (X 0) q
  have evalQ (v : Fin 1 → ℝ) : aeval v Q = Polynomial.aeval (v 0) q := by
    change ((aeval v).comp (Polynomial.aeval (X (R := ℚ) (0 : Fin 1)))) q = _
    rw [← Polynomial.aeval_algHom, aeval_X]
  have H := (Semi.le (n := 1) (X 0) (C l)).union
    (((Semi.lt (C l) (X 0)).inter (Semi.lt (X 0) (C r))).inter (Semi.le Q 0))
  simp only [aeval_X, aeval_C, map_zero, evalQ] at H
  refine Eq.mpr (congrArg (Semi 1) ?_) H
  ext v
  change v 0 ≤ x ↔ v 0 ≤ (l : ℝ) ∨
    (v 0 ∈ Ioo (l : ℝ) (r : ℝ) ∧ Polynomial.aeval (v 0) q ≤ 0)
  have Hx : x ∈ Ioo (l : ℝ) (r : ℝ) := ⟨hl,hr⟩
  constructor
  · intro h
    rcases le_or_gt (v 0) (l : ℝ) with hle | hgt
    · exact Or.inl hle
    have Hv : v 0 ∈ Ioo (l : ℝ) (r : ℝ) := ⟨hgt, h.trans_lt hr⟩
    exact Or.inr ⟨Hv, (hs.monotoneOn Hv Hx h).trans_eq hq⟩
  · rintro (hle | ⟨Hv,hp⟩)
    · exact hle.trans hl.le
    exact (hs.le_iff_le Hv Hx).mp (hp.trans_eq hq.symm)

theorem algebraicIoc {a b : ℝ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    Semi 1 ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Ioc a b) := by
  have H := (cut_mem ha).compl.inter (cut_mem hb)
  refine Eq.mpr (congrArg (Semi 1) ?_) H
  ext v
  change (a < v 0 ∧ v 0 ≤ b) ↔ (¬ v 0 ≤ a) ∧ v 0 ≤ b
  simp

/-- Principal real logarithms of positive algebraic numbers are effective. -/
theorem real_log_mem {x : ℝ} (hx : IsAlgebraic ℚ x) (h : 0 < x) : (Real.log x : ℂ) ∈ P := by
  rcases le_total 1 x with h1 | h1
  · have H := intervalInv_mem h1 (fun y ↦ y) (algebraicIoc isAlgebraic_one hx)
      (X 0) (by simp) (fun _ hy ↦ ne_of_gt (zero_lt_one.trans_le hy.1)) continuous_id
    rw [integral_inv_of_pos zero_lt_one h, div_one] at H
    exact H
  · have H := intervalInv_mem h1 (fun y ↦ y) (algebraicIoc hx isAlgebraic_one)
      (X 0) (by simp) (fun _ hy ↦ ne_of_gt (h.trans_le hy.1)) continuous_id
    rw [integral_inv_of_pos h zero_lt_one, one_div, Real.log_inv, Complex.ofReal_neg] at H
    simpa only [neg_neg] using P.neg_mem H

theorem arctan_mem {x : ℝ} (hx : IsAlgebraic ℚ x) : (Real.arctan x : ℂ) ∈ P := by
  rcases le_total 0 x with h | h
  · have H := intervalInv_mem h (fun y ↦ 1 + y ^ 2) (algebraicIoc isAlgebraic_zero hx)
      (1 + X 0 ^ 2) (by simp) (by intros; positivity) (by fun_prop)
    rw [integral_inv_one_add_sq, Real.arctan_zero, sub_zero] at H
    exact H
  · have H := intervalInv_mem h (fun y ↦ 1 + y ^ 2) (algebraicIoc hx isAlgebraic_zero)
      (1 + X 0 ^ 2) (by simp) (by intros; positivity) (by fun_prop)
    rw [integral_inv_one_add_sq, Real.arctan_zero, zero_sub, Complex.ofReal_neg] at H
    simpa only [neg_neg] using P.neg_mem H

/-- At poles Lean's tangent is zero. Treat that case explicitly. -/
theorem angle_mem {x : ℝ} (hx : IsAlgebraic ℚ (Real.tan x)) : (x : ℂ) ∈ P := by
  by_cases hc : Real.cos x = 0
  · obtain ⟨n, hn⟩ := Real.tan_eq_zero_iff.mp
      (show Real.tan x = 0 by rw [Real.tan_eq_sin_div_cos, hc, div_zero])
    rw [← hn]
    push_cast
    rw [div_eq_mul_inv]
    have h2 : IsAlgebraic ℚ (2 : ℂ) := by
      rw [← one_add_one_eq_two]
      exact isAlgebraic_one.add isAlgebraic_one
    exact P.mul_mem (P.mul_mem (P.intCast_mem n) pi_mem) (algebraic_mem h2.inv)
  · let b := Real.arctan (Real.tan x)
    have eq : Real.tan x = Real.tan b := (Real.tan_arctan _).symm
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at eq
    have hcb : Real.cos b ≠ 0 := (Real.cos_arctan_pos _).ne'
    have hs : Real.sin (x - b) = 0 := by
      rw [Real.sin_sub, sub_eq_zero, mul_comm (Real.cos x)]
      exact (div_eq_div_iff hc hcb).mp eq
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
    rw [sub_eq_iff_eq_add.mp hn.symm]
    push_cast
    exact P.add_mem (P.mul_mem (P.intCast_mem n) pi_mem) (arctan_mem hx)

private theorem real_of_alg {x : ℝ} (hx : IsAlgebraic ℚ (x : ℂ)) : IsAlgebraic ℚ x :=
  (isAlgebraic_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ)
    (algebraMap ℝ ℂ).injective).mp hx

theorem algebraic_parts {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ z.re ∧ IsAlgebraic ℚ z.im ∧ IsAlgebraic ℚ ‖z‖ := by
  have hc : IsAlgebraic ℚ (conj z) := hz.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by
    rw [← one_add_one_eq_two]
    exact isAlgebraic_one.add isAlgebraic_one
  have hi : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (n := 4) (by decide)
    rw [Complex.I_pow_four]
    exact isAlgebraic_one
  refine ⟨real_of_alg ?_, real_of_alg ?_, IsAlgebraic.of_pow (n := 2) (by decide)
    (real_of_alg ?_)⟩
  · rw [Complex.re_eq_add_conj, div_eq_mul_inv]
    exact (hz.add hc).mul h2.inv
  · rw [Complex.im_eq_sub_conj, div_eq_mul_inv]
    exact (hz.sub hc).mul (h2.mul hi).inv
  · rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    exact hz.mul hc

theorem arg_mem {z : ℂ} (hz : IsAlgebraic ℚ z) : (z.arg : ℂ) ∈ P := by
  obtain ⟨hr, hi, _⟩ := algebraic_parts hz
  apply angle_mem
  rw [Complex.tan_arg, div_eq_mul_inv]
  exact hi.mul hr.inv

/-- Complex principal logarithm, including Lean's zero extension at zero. -/
theorem log_mem {z : ℂ} (hz : IsAlgebraic ℚ z) : Complex.log z ∈ P := by
  by_cases h : z = 0
  · rw [h, Complex.log_zero]
    exact P.zero_mem
  · exact P.add_mem (real_log_mem (algebraic_parts hz).2.2 (norm_pos_iff.mpr h))
      (P.mul_mem (arg_mem hz) I_mem)

/-- Every logarithm of an algebraic number is a numerical period. -/
theorem branch_mem {z w : ℂ} (hz : IsAlgebraic ℚ z) (hw : Complex.exp w = z) : w ∈ P := by
  have hne : z ≠ 0 := hw ▸ Complex.exp_ne_zero w
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hw.trans (Complex.exp_log hne).symm)
  rw [hn]
  exact P.add_mem (log_mem hz) (P.mul_mem (P.intCast_mem n) tau_mem)

end PeriodFactor.Numbers
