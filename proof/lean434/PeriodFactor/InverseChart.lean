import PeriodFactor.MatrixOrbit
import PeriodFactor.Numbers
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polynomial closure in the general linear group

The inverse entries have a common denominator, the determinant.
On invertible comparison matrices one may test orbit closure using
ordinary entries, or entries and inverse entries together.
-/

noncomputable section
namespace PeriodFactor.Numbers
open MvPolynomial FiniteMotion
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def glPoint (B : Matrix ι ι ℂ) : (ι × ι) ⊕ (ι × ι) → ℂ :=
  Sum.elim (flat B) (flat B⁻¹)

private theorem eval_adj (B : Matrix ι ι ℂ) (hb : IsUnit B) (i j : ι) :
    aeval (flat B) ((restore (X : ι × ι → MvPolynomial (ι × ι) ℂ)).adjugate i j) =
      B.det * B⁻¹ i j := by
  let φ := aeval (R := ℂ) (flat B)
  have hφ : φ.mapMatrix (restore X) = B := by
    ext r s
    change aeval (flat B) (X (r,s) : MvPolynomial (ι × ι) ℂ) = _
    exact aeval_X _ _
  have h := B.isUnit_iff_isUnit_det.mp hb
  have e : B.det • B⁻¹ = B.adjugate := by
    rw [B.nonsing_inv_apply h,smul_smul,h.mul_val_inv,one_smul]
  change φ.mapMatrix (restore X).adjugate i j = (B.det • B⁻¹) i j
  rw [AlgHom.map_adjugate,hφ,e]

theorem clear_gl (p : MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℂ) :
    ∃ (q : MvPolynomial (ι × ι) ℂ) (n : ℕ), ∀ B : Matrix ι ι ℂ, IsUnit B →
      aeval (flat B) q = B.det^n * aeval (glPoint B) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨C c,0,fun B _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨v,m,hv⟩ := hp
    obtain ⟨w,n,hw⟩ := hq
    refine ⟨detPoly ι ℂ ^ n * v + detPoly ι ℂ ^ m * w,m+n,fun B hb => ?_⟩
    have hd : aeval (flat B) (detPoly ι ℂ) = B.det := eval_det _
    rw [map_add,map_mul,map_pow,hd,hv B hb,map_mul,map_pow,hd,hw B hb,map_add,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨v,m,hv⟩ := hp
    rcases i with ⟨i,j⟩|⟨i,j⟩
    · refine ⟨v * X (i,j),m,fun B hb => ?_⟩
      rw [map_mul,hv B hb,aeval_X,map_mul,aeval_X,mul_assoc]
      rfl
    · refine ⟨v * (restore X).adjugate i j,m+1,fun B hb => ?_⟩
      rw [map_mul,hv B hb,eval_adj B hb,map_mul,aeval_X,pow_succ]
      change _ = _ * (_ * B⁻¹ i j)
      ring

theorem gl_closure_iff {J : Type*} (f : J → Matrix ι ι ℂ) (hf : ∀ j, IsUnit (f j))
    {B : Matrix ι ι ℂ} (hb : IsUnit B) :
    (∀ p : MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℂ,
      (∀ j, aeval (glPoint (f j)) p = 0) → aeval (glPoint B) p = 0) ↔
    ∀ p : MvPolynomial (ι × ι) ℂ,
      (∀ j, aeval (flat (f j)) p = 0) → aeval (flat B) p = 0 := by
  constructor
  · intro h p hp
    have e := h (rename Sum.inl p) fun j => by
      rw [aeval_rename]
      exact hp j
    rw [aeval_rename] at e
    exact e
  · intro h p hp
    obtain ⟨q,n,hq⟩ := clear_gl p
    have e := h q fun j => by rw [hq _ (hf j),hp,mul_zero]
    rw [hq _ hb] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (B.isUnit_iff_isUnit_det.mp hb).ne_zero)

theorem glPoint_map (σ : ℂ →+* ℂ) {A : Matrix ι ι ℂ} (ha : IsUnit A) :
    glPoint (A.map σ) = σ ∘ glPoint A := by
  have inv : (A.map σ)⁻¹ = A⁻¹.map σ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp ha),Matrix.map_one] <;> simp
  funext i
  cases i with
  | inl i => rfl
  | inr i => rw [glPoint,inv]; rfl

theorem gl_twists_iff {J : Type*} (σ : J → ℂ →+* ℂ) {A B : Matrix ι ι ℂ}
    (ha : IsUnit A) (hb : IsUnit B) :
    (∀ p : MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℂ,
      (∀ j, aeval (σ j ∘ glPoint A) p = 0) → aeval (glPoint B) p = 0) ↔
    ∀ p : MvPolynomial (ι × ι) ℂ,
      (∀ j, aeval (σ j ∘ flat A) p = 0) → aeval (flat B) p = 0 := by
  have h (j : J) : IsUnit (A.map (σ j)) := ha.map (σ j).mapMatrix
  have e := gl_closure_iff (fun j => A.map (σ j)) h hb
  simp only [glPoint_map _ ha] at e
  exact e

end PeriodFactor.Numbers
