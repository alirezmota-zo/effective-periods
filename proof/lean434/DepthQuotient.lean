import Step
import Depth
import ReverseCorner

/-! # The degree (8,3,0) quotient, including the Betti rationality check -/
noncomputable section
namespace NumericalBridge.Depth
open Matrix
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence (qbar tatePeriod TriDeg ShiftHomog)
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000

def weights : Fin 3 → ℤ := ![8,3,0]
theorem triangular : TriDeg weights tatePeriod upper := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [weights,upper,tatePeriod] at * <;> rfl
def triangle := TMatrix.ofMatrix weights upper triangular

variable {n : Type} [DecidableEq n] [Fintype n] {p : RSys.Pred qbar HT}

theorem identity (Y : TMatrix n) : Y.toSys.IsHom Y.toSys 1 := by
  apply TMatrix.isHom_iff.mpr
  constructor
  · apply isRationalPoint_matrix_iff.mpr
    intro i j σ _
    change σ ((1 : Matrix n n ℂ) i j) = _
    simp [Matrix.one_apply]
  · rw [TMatrix.dR_eq, Matrix.mul_one, Units.mul_inv]
    intro i j hij
    rw [Matrix.one_apply,if_neg (fun e => hij (by rw [e,sub_self]))]

theorem quotient (F : FrameFamily p) (Y : TMatrix n) (hY : p Y.toSys)
    (M : Matrix (Fin 3) n ℂ)
    (hd : ShiftHomog weights Y.deg 0 M)
    (hs : Function.Surjective M.mulVec)
    (hc : ∀ j, M *ᵥ Y.P.val.col j ∈ plane) : p triangle.toSys := by
  let B := (triangle.P⁻¹).val * M * Y.P.val
  have e : triangle.P.val * B = M * Y.P.val := by
    unfold B
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have hr : IsRationalPoint ℚ B := by
    apply isRationalPoint_matrix_iff.mpr
    intro i j
    obtain ⟨c,hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ..).mp (hc j)
    have hv : triangle.P.val *ᵥ (fun l => (c l:ℂ)) = M *ᵥ Y.P.val.col j := by
      rw [← hc']
      ext
      simp [Finset.sum_apply,mulVec,dotProduct,Rat.smul_def,mul_comm,triangle]
    have he : B.col j = fun l => (c l:ℂ) := by
      rw [← mulVec_single_one]
      unfold B
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulVec_single_one,
        ← hv,mulVec_mulVec,Units.inv_mul,one_mulVec]
    have hentry : B i j = (c i:ℂ) := congrFun he i
    intro σ _
    change σ (B i j) = _
    rw [hentry,map_ratCast]
  have hh : Y.toSys.IsHom triangle.toSys B := TMatrix.isHom_of_period M hr hd e
  have hepi : Function.Surjective B.mulVec := by
    intro v
    obtain ⟨u,hu⟩ := hs (triangle.P.val *ᵥ v)
    refine ⟨(Y.P⁻¹).val *ᵥ u,?_⟩
    unfold B
    rw [mulVec_mulVec,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,
      ← mulVec_mulVec,hu,mulVec_mulVec,Units.inv_mul,one_mulVec]
  apply F.closed.subquotient hY
  exact ⟨.of n,Y.toSys,1,B,identity Y,by intro a b h; simpa using h,hh,hepi⟩

theorem member (F : FrameFamily p) (h : p triangle.toSys) : Member p reverseEight := by
  refine ⟨_,F.closed.dual h,?_⟩
  rw [RSys.dual_P,glDual_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end NumericalBridge.Depth
