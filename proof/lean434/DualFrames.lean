import CellCover
import Step

/-! # Dual mixed Tate systems in a rational Betti basis -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers OddReflection Matrix
open OAI.NumberTheory.Transcendence (qbar gradeUnit_val)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.MixedTate
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 230000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : RSys.Pred qbar HT}

structure Graded (p : RSys.Pred qbar HT) (w : ι → ℕ) (B : Matrix ι ι ℂ) where
  X : RSys qbar HT ι
  mem : p X
  comparison : (X.P⁻¹).val = B
  action : ∀ t : ℂˣ, (X.T (t,1)).val * B = B * diagonal (fun i => (t:ℂ)^w i)

namespace Graded

def dual (cl : p.TensorClosed) (M : TMatrix ι) (hm : p M.toSys)
    (w : ι → ℕ) (hw : ∀ i, M.deg i = (w i:ℤ)) : Graded p w M.P.valᵀ where
  X := M.toSys.dual
  mem := cl.dual hm
  comparison := by rw [RSys.dual_P,glDual_inv_val,TMatrix.toSys_P]
  action t := by
    have e := dual_action M (t,1)
    rw [RSys.dual_P,glDual_inv_val,TMatrix.toSys_P,gradeUnit_val,transpose_mul,
      diagonal_transpose] at e
    simpa only [hw,mul_one,zpow_natCast,Units.val_pow_eq_pow_val] using e

def conjugated (X : RSys qbar HT ι) (Q : GL ι ℂ) : RSys qbar HT ι where
  P := Q * X.P * Q⁻¹
  T u := Q * X.T u * Q⁻¹

theorem conj_mem (cl : p.TensorClosed) (X : RSys qbar HT ι) (hx : p X)
    (Q : GL ι ℂ) (hq : ∀ σ : GalC, Q.val.map σ = Q.val) :
    p (conjugated X Q) := by
  have rat (K : IntermediateField ℚ ℂ) : IsRationalPoint K Q.val := by
    apply isRationalPoint_matrix_iff.mpr
    intro i j σ _
    exact congrArg (fun A => A i j) (hq σ)
  have h : X.IsHom (conjugated X Q) Q.val := by
    constructor
    · apply isRationalPoint_matrix_iff.mpr
      intro i j σ _
      exact congrArg (fun A => A i j) (hq σ)
    · change IsRationalPoint qbar ((Q * X.P * Q⁻¹) * Q * X.P⁻¹).val
      rw [show (Q * X.P * Q⁻¹) * Q * X.P⁻¹ = Q by group]
      exact rat _
    intro u
    change _ = (Q * X.T u * Q⁻¹).val * Q.val
    rw [Units.val_mul,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one,Units.val_mul]
  have hid : X.IsHom X 1 := by
    constructor
    · apply isRationalPoint_matrix_iff.mpr
      intro i j σ _
      change σ ((1 : Matrix ι ι ℂ) i j) = _
      simp [Matrix.one_apply]
    · rw [RSys.dR,Matrix.mul_one,Units.mul_inv]
      apply isRationalPoint_matrix_iff.mpr
      intro i j σ _
      change σ ((1 : Matrix ι ι ℂ) i j) = _
      simp [Matrix.one_apply]
    intro i
    rw [one_mul,mul_one]
  apply cl.subquotient hx
  refine ⟨.of ι,X,1,Q.val,hid,by intro a b h; simpa using h,h,fun v => ⟨(Q⁻¹).val *ᵥ v,?_⟩⟩
  rw [mulVec_mulVec,Units.mul_inv,one_mulVec]

def change {B : Matrix ι ι ℂ} {w : ι → ℕ} (D : Graded p w B) (cl : p.TensorClosed)
    (Q : GL ι ℂ) (hq : ∀ σ : GalC, Q.val.map σ = Q.val)
    (A : Matrix ι ι ℂ) (v : ι → ℕ) (ha : Q.val * B * (Q⁻¹).val = A)
    (hv : ∀ t : ℂˣ, Q.val * diagonal (fun i => (t:ℂ)^w i) * (Q⁻¹).val =
      diagonal (fun i => (t:ℂ)^v i)) : Graded p v A where
  X := conjugated D.X Q
  mem := conj_mem cl _ D.mem Q hq
  comparison := by
    change ((Q * D.X.P * Q⁻¹)⁻¹).val = _
    rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← mul_assoc,
      Units.val_mul,Units.val_mul,D.comparison,ha]
  action t := by
    change (Q * D.X.T (t,1) * Q⁻¹).val * A = _
    rw [← ha,← hv,Units.val_mul,Units.val_mul]
    simp only [← Matrix.mul_assoc,Q.inv_mul_cancel_right]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (D.X.T _).val,D.action,Matrix.mul_assoc]

end Graded
end NumericalBridge
