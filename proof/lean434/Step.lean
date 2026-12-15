import FamilyTest
import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Sys
import OAI.NumberTheory.Transcendence.Shared.Logs
import PeriodFactor.Logarithms

/-! # Odd extension classes and the sign in the Hodge torus -/
noncomputable section
namespace NumericalBridge
open Matrix ComplexConjugate
open PeriodFactor.Numbers PeriodFactor.FiniteMotion
open OAI.NumberTheory.Transcendence (qbar gradeUnit gradeUnit_val tatePeriod logSpace mem_logSpace)
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000

theorem dual_action {n : Type} [DecidableEq n] [Fintype n] (M : TMatrix n) (u : HT) :
    (M.toSys.dual.T u).val * (M.toSys.dual.P⁻¹).val =
      ((gradeUnit M.deg (u.1 * u.2)).val * M.P.val)ᵀ := by
  rw [RSys.dual_T, RSys.dual_P, glDual_val, glDual_inv_val, ← transpose_mul,
    TMatrix.toSys_T, TMatrix.toSys_P]
  change (M.P * (M.P⁻¹ * gradeUnit M.deg ((u.1 * u.2)⁻¹) * M.P)⁻¹).valᵀ = _
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul,
    ← map_inv, inv_inv]
  rfl

theorem sign_move (d : ℕ) (hd : Odd (d+1)) (z : ℂ) :
    let X := (TMatrix.step d z).toSys.dual
    ((X.T (-1,1)).val * (X.P⁻¹).val) 1 0 = -z := by
  dsimp only
  rw [dual_action, transpose_apply, gradeUnit_val, diagonal_mul, TMatrix.step_deg,
    TMatrix.step_P]
  change ((((-1:ℂˣ)*1) ^ ((d:ℤ)+1)).val : ℂ) * z = -z
  rw [mul_one, ← Nat.cast_succ, zpow_natCast, Units.val_pow_eq_pow_val]
  change (-1:ℂ) ^ (d+1) * z = -z
  rw [hd.neg_one_pow,neg_one_mul]

variable {p : RSys.Pred qbar HT}
namespace FrameFamily
variable (F : FrameFamily p)
include F

theorem step_trans {d : ℕ} {z : ℂ} (hd : Odd (d+1)) (hz : z ≠ 0)
    (h : p (TMatrix.step d z).toSys) : Transcendental ℚ z := by
  let Y := (TMatrix.step d z).toSys.dual
  have O := system_orbit Y (F.comparison _ (F.closed.dual h))
  intro ha
  let a : k := ⟨z,mem_algebraicClosure_iff.mpr ha⟩
  have he := O.generic (Y.T (-1,1)) (Y.T_mem_group _)
    (MvPolynomial.X (1,0) - MvPolynomial.C a) (by
      rw [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero]; rfl)
  rw [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero] at he
  have he' : -z = z := (sign_move d hd z).symm.trans he
  exact hz (by linear_combination -he' / 2)

theorem step_prime {d : ℕ} {y : P} (hd : Odd (d+1)) (nz : (y:ℂ) ≠ 0)
    (hy : conj (y:ℂ) = (y:ℂ)) (h : p (TMatrix.step d (y:ℂ)).toSys) :
    Prime y := by
  have H : Member p !![((tau^(d+1):P):ℂ),0;(y:ℂ),1] := by
    refine ⟨_,F.closed.dual h,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨D,R⟩ := F.pair (t := tau^(d+1)) (y := y) H
  apply D.prime_of_transcendental R (pow_ne_zero _ tau_cne) _ hy (F.step_trans hd nz h)
  have et : conj (tau : ℂ) = -(tau : ℂ) := by
    simp only [coe_tau,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  change conj ((tau:ℂ)^(d+1)) = -((tau:ℂ)^(d+1))
  rw [map_pow,et,hd.neg_pow]

theorem log_of_kummer {y : P} (nz : (y:ℂ) ≠ 0) (hy : conj (y:ℂ) = (y:ℂ))
    (h : p (kummer y)) : Prime y := F.step_prime (d := 0) (by decide) nz hy h

theorem real_logs (K : ∀ z ∈ logSpace, p (kummer z))
    {x : ℝ} (hx : IsAlgebraic ℚ x) (hp : 0 < x) (hu : x ≠ 1) :
    Prime (⟨(Real.log x : ℂ),real_log_mem hx hp⟩ : P) := by
  apply F.log_of_kummer
  · exact Complex.ofReal_ne_zero.mpr (show Real.log x ≠ 0 from fun h =>
      hu (by rw [← Real.exp_log hp,h,Real.exp_zero]))
  · exact Complex.conj_ofReal _
  · apply K
    change (Real.log x : ℂ) ∈ logSpace
    rw [mem_logSpace,← Complex.ofReal_exp,Real.exp_log hp]
    exact mem_algebraicClosure_iff.mpr (hx.algebraMap (A := ℂ))

theorem log_two (K : ∀ z ∈ logSpace, p (kummer z)) : Prime logTwo := by
  apply F.prime_log
  have hl : (logTwo:ℂ) ∈ logSpace := by
    rw [mem_logSpace,coe_logTwo,Complex.exp_log (by norm_num)]
    exact_mod_cast qbar.natCast_mem 2
  refine ⟨_,F.closed.dual (K _ hl),?_⟩
  rw [RSys.dual_P,glDual_inv_val,kummer_P]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end FrameFamily
end NumericalBridge
