import GlueGrading
import PeriodFactor.GradedTest
import Mathlib.Data.Matrix.Mul

/-! # Recovering a graded path and its derivative from one finite row

The columns of the chosen change of basis give eigenvectors for doubling.
Uniqueness of the global grading determines each monomial, so differentiating
the resulting row simply replaces each doubling eigenvalue by its weight.
-/

namespace PeriodFactor.Moving.Grading
open Polynomial Matrix

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem row_action_mul (r : ι → A) (q v : Matrix ι ι k) (j : ι) :
    (∑ b, v b j • ∑ l, q l b • r l) = ∑ l, (q * v) l j • r l := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

variable [CharZero k] {F : A →ₐ[k] A} (G : Grading k A)
    (hf : ∀ a, (G.H a).eval 2 = F a) (r : ι → A) (q v : Matrix ι ι k) (w : ι → ℕ)
    (hq : q * v = 1) (hv : v * q = 1)
    (hr : ∀ j, F (r j) = ∑ l, (q * diagonal (fun a => (2 : k)^w a) * v) l j • r l)

include hf hq hv hr

theorem row_polynomial (j : ι) : G.H (r j) =
    ∑ b, monomial (w b) (v b j • ∑ l, q l b • r l) := by
  have eig (b : ι) : F (∑ l, q l b • r l) = (2 : A)^w b * ∑ l, q l b • r l := by
    rw [map_sum]
    simp only [map_smul, hr]
    rw [row_action_mul, Matrix.mul_assoc _ v q, hv, Matrix.mul_one]
    calc
      _ = (2 : k)^w b • ∑ l, q l b • r l := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.mul_diagonal, smul_smul, mul_comm]
      _ = _ := by rw [Algebra.smul_def, map_pow, map_ofNat]
  have er : r j = ∑ b, v b j • ∑ l, q l b • r l := by
    rw [row_action_mul, hq]
    simp [Matrix.one_apply, ite_smul]
  conv_lhs => rw [er, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, G.monomial_of_doubling hf (eig b), smul_monomial]

theorem row_tangent (j : ι) : tangent G.H (r j) =
    ∑ l, (q * diagonal (fun a => (w a : k)) * v) l j • r l := by
  rw [tangent_apply, G.row_polynomial hf r q v w hq hv hr, map_sum, eval_finset_sum,
    Matrix.mul_assoc, ← row_action_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [derivative_monomial, eval_monomial, one_pow, mul_one, Matrix.diagonal_mul,
    ← smul_smul, Algebra.smul_def (w b : k), map_natCast, mul_comm]

end PeriodFactor.Moving.Grading
