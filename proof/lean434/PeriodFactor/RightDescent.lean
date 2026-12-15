import PeriodFactor.RightMatrix
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Descent of the differentiated right action

The vector field Y ↦ Y T differentiates a polynomial over k to a polynomial
whose coefficients are k-linear expressions in the entries of T. This allows
a scalar projection to act on T before evaluating at the comparison matrix.
The set of translates need not be closed under multiplication.
-/

noncomputable section
namespace PeriodFactor.RightDescent
open MvPolynomial FiniteMotion

variable {k K ι σ : Type*} [Field k] [Field K] [Algebra k K]

/-- Apply the linear projection coefficient by coefficient. -/
def transform (L : K →ₗ[k] K) : MvPolynomial σ K →+ MvPolynomial σ K :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom L.toAddMonoidHom).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

@[simp] theorem coeff_transform (L : K →ₗ[k] K) (p : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (transform L p).coeff m = L (p.coeff m) := rfl

theorem transform_term (L : K →ₗ[k] K) (a : K) (p : MvPolynomial σ k) :
    transform L (C a * map (algebraMap k K) p) =
      C (L a) * map (algebraMap k K) p := by
  ext m
  rw [coeff_transform, coeff_C_mul, coeff_C_mul, coeff_map, mul_comm a,
    ← Algebra.smul_def, map_smul, Algebra.smul_def, mul_comm]

variable [Fintype ι]

/-- The directional derivative evaluated at a matrix. -/
def directional (B D : Matrix ι ι K) (p : MvPolynomial (ι × ι) k) : K :=
  ∑ ij, aeval (flat B) (pderiv ij p) * flat D ij

theorem directional_add (B D : Matrix ι ι K) (p q : MvPolynomial (ι × ι) k) :
    directional B D (p + q) = directional B D p + directional B D q := by
  simp only [directional, map_add, add_mul, Finset.sum_add_distrib]

theorem directional_mul (B D : Matrix ι ι K) (p q : MvPolynomial (ι × ι) k) :
    directional B D (p * q) = aeval (flat B) p * directional B D q +
      directional B D p * aeval (flat B) q := by
  simp only [directional, pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  · exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _

@[simp] theorem directional_C (B D : Matrix ι ι K) (a : k) :
    directional B D (C a) = 0 := by simp [directional]

@[simp] theorem directional_X (B D : Matrix ι ι K) (ij : ι × ι) :
    directional (k := k) B D (X ij) = flat D ij := by
  classical
  rw [directional, Finset.sum_eq_single ij]
  · rw [pderiv_X_self, map_one, one_mul]
  · intro a _ h
    rw [pderiv_X_of_ne (Ne.symm h), map_zero, zero_mul]
  · simp

/-- The polynomial Y ↦ dp(Y)[Y T], with all dependence on T in the constants. -/
def right (T : Matrix ι ι K) (p : MvPolynomial (ι × ι) k) : MvPolynomial (ι × ι) K :=
  ∑ ij : ι × ι, ∑ t, C (T t ij.2) * map (algebraMap k K) (pderiv ij p * X (ij.1, t))

theorem transform_right (L : K →ₗ[k] K) (T : Matrix ι ι K) (p : MvPolynomial (ι × ι) k) :
    transform L (right T p) = right (T.map L) p := by
  simp only [right, map_sum, transform_term, Matrix.map_apply]

theorem eval_right (B T : Matrix ι ι K) (p : MvPolynomial (ι × ι) k) :
    eval (flat B) (right T p) = directional B (B*T) p := by
  simp only [right, map_sum, map_mul, eval_C, map_X, eval_X, eval_map, directional, aeval_def,
    flat, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl fun t _ =>
    (mul_comm _ _).trans (mul_assoc _ _ _)

variable [DecidableEq ι]

/-- If the translated derivatives vanish, project the conjugated infinitesimal
matrix entrywise. The resulting right velocity respects the original relation. -/
theorem descend_one {B Z : Matrix ι ι K} (hB : IsUnit B) (G : Set (Matrix ι ι K))
    (L : K →ₗ[k] K)
    (hG : ∀ f : MvPolynomial (ι × ι) K, (∀ g ∈ G, eval (flat (g * B)) f = 0) →
      eval (flat B) (transform L f) = 0)
    (p : MvPolynomial (ι × ι) k)
    (hp : ∀ g ∈ G, directional (g * B) (g * Z * B) p = 0) :
    directional B (B * (B⁻¹ * Z * B).map L) p = 0 := by
  rw [← eval_right, ← transform_right]
  apply hG
  intro g hg
  have h : (g * B) * (B⁻¹ * Z * B) = g * Z * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc g B,
        Matrix.mul_nonsing_inv B (B.isUnit_iff_isUnit_det.mp hB), Matrix.mul_one]
  rw [eval_right, h]
  exact hp g hg

theorem descend {B Z : Matrix ι ι K} (hB : IsUnit B) (G : Set (Matrix ι ι K))
    (L : K →ₗ[k] K)
    (hG : ∀ f : MvPolynomial (ι × ι) K, (∀ g ∈ G, eval (flat (g * B)) f = 0) →
      eval (flat B) (transform L f) = 0)
    (hd : ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 →
      ∀ g ∈ G, directional (g * B) (g * Z * B) p = 0) :
    ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 →
      directional B (B * (B⁻¹ * Z * B).map L) p = 0 :=
  fun p hp => descend_one hB G L hG p (hd p hp)

end PeriodFactor.RightDescent
