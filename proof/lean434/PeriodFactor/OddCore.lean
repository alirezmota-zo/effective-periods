import PeriodFactor.HarmonicOdd
import PeriodFactor.HarmonicFrame

/-!
# Replacing the lower Hoffman generators by odd single zeta values

The weight-five and weight-seven table identities are triangular. Their
leading coefficients are nonzero rationals, so they can be inverted in
every subalgebra over the algebraic numbers.
-/

noncomputable section
namespace PeriodFactor.Numbers
open Harmonic ComplexConjugate

def zetaSeven : P :=
  ⟨(Z [7] : ℂ), zetaLog_le (Z_mem_zetaLog (good_adm (by decide)))⟩

theorem coe_zetaSeven : (zetaSeven : ℂ) = riemannZeta 7 := by
  simpa [zetaSeven] using single_nat 7 (by decide)

private theorem single_pos {a : ℕ} (ha : 1 < a) : 0 < Z [a] := by
  have hadm : Adm [a] := good_adm (by simp [good,ha])
  apply lt_of_lt_of_le _ (H_le_Z (summable_A hadm) 1)
  rw [show (1 : ℕ) = 0+1 from rfl, H_succ, A_succ, H_nil]
  simp [H]

theorem pos3 : 0 < (zetaThree : ℂ).re := by
  rw [← Z_three, Complex.ofReal_re]
  exact single_pos (by decide)

theorem pos5 : 0 < (zetaFive : ℂ).re := single_pos (a := 5) (by decide)
theorem pos7 : 0 < (zetaSeven : ℂ).re := single_pos (a := 7) (by decide)

theorem nz3 : (zetaThree : ℂ) ≠ 0 := fun h => pos3.ne' (congrArg Complex.re h)
theorem nz5 : (zetaFive : ℂ) ≠ 0 := fun h => pos5.ne' (congrArg Complex.re h)
theorem nz7 : (zetaSeven : ℂ) ≠ 0 := fun h => pos7.ne' (congrArg Complex.re h)

theorem real3 : conj (zetaThree : ℂ) = (zetaThree : ℂ) := by
  rw [← Z_three, Complex.conj_ofReal]
theorem real5 : conj (zetaFive : ℂ) = (zetaFive : ℂ) := Complex.conj_ofReal (Z [5])
theorem real7 : conj (zetaSeven : ℂ) = (zetaSeven : ℂ) := Complex.conj_ofReal (Z [7])

variable {S : Subalgebra k ℂ}

private theorem basel_mem (ht : (tau : ℂ) ∈ S) : (Z [2] : ℂ) ∈ S := by
  rw [Z_basel, div_eq_mul_inv]
  apply S.mul_mem (S.neg_mem (S.pow_mem ht 2))
  simpa only [map_inv₀,map_ofNat] using S.algebraMap_mem (24 : k)⁻¹

private theorem affine_mem {a x y : ℂ} (c : k) (hc : c ≠ 0) (ha : a ∈ S)
    (he : y = a + algebraMap k ℂ c * x) : x ∈ S ↔ y ∈ S := by
  constructor
  · intro hx
    rw [he]
    exact S.add_mem ha (S.mul_mem (S.algebraMap_mem c) hx)
  · intro hy
    have hx := S.mul_mem (S.algebraMap_mem c⁻¹) (S.sub_mem hy ha)
    rw [he, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
      map_one, one_mul] at hx
    exact hx

theorem mem5_iff (ht : (tau : ℂ) ∈ S) (h3 : (zetaThree : ℂ) ∈ S) :
    (zeta32 : ℂ) ∈ S ↔ (zetaFive : ℂ) ∈ S := by
  have h4 : (4 / 9 : ℂ) ∈ S := by
    simpa only [map_div₀, map_ofNat] using S.algebraMap_mem (4 / 9 : k)
  refine affine_mem (2 / 9) (by norm_num) (S.mul_mem (S.mul_mem h4 (basel_mem ht)) h3) ?_
  rw [map_div₀, map_ofNat, map_ofNat, ← Z_three]
  exact Table.value_z5

theorem mem7_iff (ht : (tau : ℂ) ∈ S) (h3 : (zetaThree : ℂ) ∈ S) (h32 : (zeta32 : ℂ) ∈ S) :
    (zeta322 : ℂ) ∈ S ↔ (zetaSeven : ℂ) ∈ S := by
  have ha : (1136 / 4365 : ℂ) ∈ S := by
    simpa only [map_div₀, map_ofNat] using S.algebraMap_mem (1136 / 4365 : k)
  have hb : (128 / 873 : ℂ) ∈ S := by
    simpa only [map_div₀, map_ofNat] using S.algebraMap_mem (128 / 873 : k)
  have h2 := basel_mem ht
  refine affine_mem (-16 / 291) (by norm_num)
    (S.add_mem (S.mul_mem (S.mul_mem ha (S.pow_mem h2 2)) h3)
      (S.mul_mem (S.mul_mem hb h2) h32)) ?_
  rw [map_div₀, map_neg, map_ofNat, map_ofNat, ← Z_three]
  exact Table.value_z7

end PeriodFactor.Numbers
