module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# Effective numerical periods inside the complex numbers

We use the algebra generated over the algebraic numbers by absolutely convergent
integrals of rational functions on rational semialgebraic sets, in arbitrary
finite dimension. Denominators are required to be nonzero on the domain.
No Tate period is inverted. The integrals are actual Lebesgue integrals.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory MvPolynomial

abbrev k := ↥(algebraicClosure ℚ ℂ)

/-- Rational semialgebraic sets, presented by their finite Boolean formulas. -/
inductive Semi (n : ℕ) : Set (Fin n → ℝ) → Prop where
  | lt (p q : MvPolynomial (Fin n) ℚ) : Semi n {x | aeval x p < aeval x q}
  | le (p q : MvPolynomial (Fin n) ℚ) : Semi n {x | aeval x p ≤ aeval x q}
  | inter {s t} : Semi n s → Semi n t → Semi n (s ∩ t)
  | union {s t} : Semi n s → Semi n t → Semi n (s ∪ t)
  | compl {s} : Semi n s → Semi n sᶜ

/-- The real rational-integral generators, considered in ℂ. -/
def generators : Set ℂ :=
  {z | ∃ (n : ℕ) (s : Set (Fin n → ℝ)) (p q : MvPolynomial (Fin n) ℚ),
    Semi n s ∧ (∀ x ∈ s, aeval x q ≠ (0 : ℝ)) ∧
    IntegrableOn (fun x ↦ aeval x p / aeval x q) s ∧
    z = ((∫ x in s, aeval x p / aeval x q : ℝ) : ℂ)}

/-- Numerical effective period algebra, in the rational integral presentation. -/
def P : Subalgebra k ℂ := Algebra.adjoin k generators

theorem algebraic_mem {x : ℂ} (h : IsAlgebraic ℚ x) : x ∈ P :=
  P.algebraMap_mem (⟨x, mem_algebraicClosure_iff.mpr h⟩ : k)

theorem I_mem : Complex.I ∈ P := by
  apply algebraic_mem
  apply IsAlgebraic.of_pow (n := 4) (by decide)
  rw [Complex.I_pow_four]
  exact isAlgebraic_one

theorem integral_mem {n : ℕ} {s : Set (Fin n → ℝ)} (hs : Semi n s)
    (p q : MvPolynomial (Fin n) ℚ) (hn : ∀ x ∈ s, aeval x q ≠ (0 : ℝ))
    (hi : IntegrableOn (fun x ↦ aeval x p / aeval x q) s) :
    ((∫ x in s, aeval x p / aeval x q : ℝ) : ℂ) ∈ P :=
  Algebra.subset_adjoin (s := generators) ⟨n, s, p, q, hs, hn, hi, rfl⟩

theorem volume_mem {n : ℕ} {s : Set (Fin n → ℝ)} (hs : Semi n s)
    (h : volume s ≠ ⊤) : (volume.real s : ℂ) ∈ P := by
  have H := integral_mem hs 1 1 (by simp) (by
    simp only [map_one, div_one]
    exact integrableOn_const h)
  simpa only [map_one, div_one, setIntegral_const, smul_eq_mul, mul_one] using H

/-- Transport an interval integral to the single-coordinate presentation. -/
theorem intervalInv_mem {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hs : Semi 1 ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Ioc a b))
    (q : MvPolynomial (Fin 1) ℚ) (he : ∀ x : Fin 1 → ℝ, aeval x q = f (x 0))
    (hn : ∀ x ∈ Icc a b, f x ≠ 0) (hc : Continuous f) :
    ((∫ x in a..b, (f x)⁻¹ : ℝ) : ℂ) ∈ P := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hp := volume_preserving_funUnique (Fin 1) ℝ
  have hi : IntegrableOn (fun x ↦ (f x)⁻¹) (Ioc a b) :=
    (hc.continuousOn.inv₀ hn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hab,
    ← hp.setIntegral_preimage_emb e.measurableEmbedding (fun x ↦ (f x)⁻¹) (Ioc a b)]
  have key : (fun x : Fin 1 → ℝ ↦ aeval x (1 : MvPolynomial (Fin 1) ℚ) / aeval x q) =
      (fun x ↦ (f x)⁻¹) ∘ e := by
    funext x
    rw [he, map_one, one_div]
    rfl
  have mem := integral_mem hs 1 q (by
    intro x hx
    rw [he]
    exact hn (e x) (Ioc_subset_Icc_self hx)) (by
      rw [key]
      exact (hp.integrableOn_comp_preimage e.measurableEmbedding).mpr hi)
  rw [key] at mem
  exact mem

theorem pi_mem : (Real.pi : ℂ) ∈ P := by
  have hs : Semi 1 ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Ioc 0 1) := by
    have h := (Semi.lt (n := 1) 0 (X 0)).inter (Semi.le (X 0) 1)
    simp only [map_zero, map_one, aeval_X] at h
    exact h
  have h := intervalInv_mem zero_le_one (fun x ↦ 1 + x ^ 2) hs (1 + X 0 ^ 2)
    (by simp) (by intros; positivity) (by fun_prop)
  rw [integral_inv_one_add_sq, Real.arctan_one, Real.arctan_zero, sub_zero] at h
  have H := P.mul_mem (P.natCast_mem 4) h
  convert H using 1
  push_cast
  ring

theorem tau_mem : 2 * (Real.pi : ℂ) * Complex.I ∈ P :=
  P.mul_mem (P.mul_mem (by norm_num) pi_mem) I_mem

def tau : P := ⟨_, tau_mem⟩

@[simp] theorem coe_tau : (tau : ℂ) = 2 * (Real.pi : ℂ) * Complex.I := rfl

theorem tau_ne_zero : tau ≠ 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  intro h
  have eq := congrArg (fun z : P ↦ (z : ℂ)) h
  exact mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hπ) Complex.I_ne_zero eq

theorem logTwo_mem : Complex.log 2 ∈ P := by
  have hs : Semi 1 ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Ioc 1 2) := by
    have h := (Semi.lt (n := 1) 1 (X 0)).inter (Semi.le (X 0) 2)
    simp only [map_one, map_ofNat, aeval_X] at h
    exact h
  have h := intervalInv_mem (by norm_num : (1:ℝ) ≤ 2) (fun x ↦ x) hs (X 0) (by simp)
    (fun _ hx ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)) continuous_id
  rw [integral_inv_of_pos (by norm_num) (by norm_num), div_one,
      Complex.ofReal_log (by norm_num), Complex.ofReal_ofNat] at h
  exact h

def logTwo : P := ⟨_, logTwo_mem⟩

@[simp] theorem coe_logTwo : (logTwo : ℂ) = Complex.log 2 := rfl

/-!
A positive algebraic integrand can be handled by the volume below its graph.
The following form covers the symmetric beta integral with rational parameters
strictly between zero and one. It uses a rational polynomial inequality in two
variables, with the degree determined by the denominator of the parameter.
-/
theorem root_mem {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x) (m n : ℕ) (hn : 0 < n)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, (f x)^n * (x*(1-x))^m = 1) :
    ((∫ x in Ioo 0 1, f x : ℝ) : ℂ) ∈ P := by
  let s := regionBetween (0 : ℝ → ℝ) f (Ioo 0 1)
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have hs : Semi 2 (e ⁻¹' s) := by
    let p : MvPolynomial (Fin 2) ℚ := X 1 ^ n * (X 0 * (1 - X 0)) ^ m
    have hpoly := ((Semi.lt (n := 2) 0 (X 0)).inter (Semi.lt (X 0) 1)).inter
      ((Semi.lt 0 (X 1)).inter (Semi.lt p 1))
    simp only [p, map_pow, map_mul, map_zero, map_one, map_sub, aeval_X] at hpoly
    refine Eq.mpr (congrArg (Semi 2) ?_) hpoly
    ext x
    change (x 0 ∈ Ioo (0 : ℝ) 1 ∧ (0 < x 1 ∧ x 1 < f (x 0))) ↔
      (x 0 ∈ Ioo (0 : ℝ) 1 ∧ (0 < x 1 ∧ (x 1)^n * (x 0 * (1 - x 0))^m < 1))
    apply and_congr_right
    intro hx
    apply and_congr_right
    intro hy
    have hmul : 0 < (x 0 * (1 - x 0))^m :=
      pow_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) _
    exact (pow_lt_pow_iff_left₀ hy.le (hpos _ hx) hn.ne').symm.trans
      ((mul_lt_mul_iff_of_pos_right hmul).symm.trans (by rw [h _ hx]))
  have hvol : volume (e ⁻¹' s) = ENNReal.ofReal (∫ x in Ioo 0 1, f x) := by
    rw [(volume_preserving_finTwoArrow ℝ).measure_preimage_equiv s, Measure.volume_eq_prod]
    have H := volume_regionBetween_eq_integral (f := (0 : ℝ → ℝ))
      (by exact integrableOn_zero) hf measurableSet_Ioo hpos
    simpa only [sub_zero] using H
  have hmem := volume_mem hs (by rw [hvol]; exact ENNReal.ofReal_ne_top)
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo hpos)]
    at hmem
  exact hmem

end PeriodFactor.Numbers
