import PeriodFactor.SeedTwo
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! # The explicit triangular matrix in weight eight -/
noncomputable section
namespace PeriodFactor.Numbers
open Matrix

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

def cornerEight : P := algebraMap k P (-(5 : k)⁻¹) * zeta35

theorem cornerEight_val : (cornerEight : ℂ) = -(zeta35 : ℂ) / 5 := by
  change algebraMap k ℂ (-(5 : k)⁻¹) * (zeta35 : ℂ) = _
  rw [map_neg,map_inv₀,map_ofNat]
  ring

theorem cornerEight_top (G : GeneratingFrame) : (cornerEight : ℂ) ∈ G.before 5 := by
  let S := (G.before 5).comap P.val
  have ht : tau ∈ S :=
    G.before_mono (show 0 ≤ 5 by decide) (Algebra.subset_adjoin (Set.mem_singleton _))
  have hx : zetaThree ∈ S :=
    G.before_mono (show 2 ≤ 5 by decide) (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hy : zeta32 ∈ S :=
    G.before_mono (show 3 ≤ 5 by decide) (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hz : zeta332 ∈ S :=
    show (zeta332 : ℂ) ∈ G.before 5 from Algebra.subset_adjoin (Set.mem_insert _ _)
  have he : zeta35 = algebraMap k P (540 : k)⁻¹ *
      (hoffmanLower tau zetaThree zeta32 - 200 * zeta332) := by
    rw [← hoffman_eight,add_sub_cancel_left,← mul_assoc]
    have h : algebraMap k P (540 : k)⁻¹ * 540 = 1 := by
      simpa only [map_one,map_mul,map_ofNat] using
        congrArg (algebraMap k P) (inv_mul_cancel₀ (by norm_num : (540 : k) ≠ 0))
    rw [h,one_mul]
  change cornerEight ∈ S
  rw [cornerEight,he]
  exact S.mul_mem (S.algebraMap_mem _) (S.mul_mem (S.algebraMap_mem _)
    (S.sub_mem (hoffmanLower_mem S ht hx hy) (S.mul_mem (S.natCast_mem 200) hz)))

def blockEight : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(tau : ℂ)^8, 0, 0;
     (tau : ℂ)^5 * (zetaThree : ℂ), (tau : ℂ)^5, 0;
     (cornerEight : ℂ), (zetaFive : ℂ), 1]

theorem blockEight_det : blockEight.det = (tau : ℂ)^13 := by
  simp [Matrix.det_fin_three,blockEight]
  ring

theorem blockEight_unit : IsUnit blockEight := by
  rw [Matrix.isUnit_iff_isUnit_det,blockEight_det]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ tau_cne)

def leftEight (s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![s^8, 0, 0;
     (s^8 - s^5) * ratio zetaThree 3, s^5, 0;
     ((s^8 - 1) * (cornerEight : ℂ) - (s^5 - 1) * (zetaFive : ℂ) * (zetaThree : ℂ)) /
       (tau : ℂ)^8, (s^5 - 1) * ratio zetaFive 5, 1]

theorem leftEight_mul (s : ℂ) :
    leftEight s * blockEight = blockEight * diagonal ![s^8,s^5,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,leftEight,blockEight,ratio] <;>
    field_simp [tau_cne] <;> ring

end PeriodFactor.Numbers
