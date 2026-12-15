import PeriodFactor.HarmonicNamed

/-! Alternative form using odd single zeta values and one Lyndon word. -/
noncomputable section
namespace PeriodFactor
namespace Harmonic

open Numbers

theorem single_nat (a : ℕ) (h : 1 < a) : (Z [a] : ℂ) = riemannZeta a := Z_single h

/-- An independent elimination using the complete reduction tables. -/
theorem classical_eight :
    (Z [2,3,3] : ℂ) + 27/10 * (Z [5,3] : ℂ) =
      793/120 * (Z [8] : ℂ) + 2 * (Z [2] : ℂ) * (Z [3] : ℂ)^2 -
      9 * (Z [3] : ℂ) * (Z [5] : ℂ) := by
  rw [Table.value_z53, Table.value_z5, Table.value_z8]
  ring

end Harmonic

namespace Numbers
open Harmonic
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

def zetaFive : P :=
  ⟨(Z [5] : ℂ), zetaLog_le (Z_mem_zetaLog (good_adm (by decide)))⟩

theorem coe_zetaFive : (zetaFive : ℂ) = riemannZeta 5 := by
  simpa using! single_nat 5 (by decide)

theorem zetaFive_ne_zeta332 : zetaFive ≠ zeta332 :=
  fun h => Z332_lt_five.ne' (Complex.ofReal_injective (congrArg P.val h))

theorem weight_eight_riemann :
    mzv ([3,3,2] : List ℕ).get + 27/10 * (zeta35 : ℂ) =
      793/120 * riemannZeta 8 + 2 * riemannZeta 2 * riemannZeta 3 ^ 2 -
        9 * riemannZeta 3 * riemannZeta 5 := by
  rw [← zeta332_mzv, ← Z_35]
  have e := classical_eight
  rw [single_nat 8 (by decide),single_nat 2 (by decide),single_nat 3 (by decide),
    single_nat 5 (by decide)] at e
  simpa only [Nat.cast_ofNat] using! e

theorem weight_eight_odd :
    200 * zeta332 + 540 * zeta35 =
      algebraMap k P (793/1451520) * tau^8 -
      algebraMap k P (50/3) * tau^2 * zetaThree^2 - 1800 * zetaThree * zetaFive := by
  have e := classical_eight
  rw [Table.value_z8, Z_basel, Z_three, Z_35] at e
  apply Subtype.ext
  change 200 * (Z [2,3,3] : ℂ) + 540 * (zeta35 : ℂ) =
    algebraMap k ℂ (793/1451520) * (tau : ℂ)^8 -
    algebraMap k ℂ (50/3) * (tau : ℂ)^2 * (zetaThree : ℂ)^2 -
      1800 * (zetaThree : ℂ) * (Z [5] : ℂ)
  rw [map_div₀,map_div₀,map_ofNat,map_ofNat,map_ofNat,map_ofNat]
  linear_combination 200 * e

theorem Coordinates.prime_zeta35_of_odd {σ : Type} {B : Subalgebra k ℂ} (Q : Coordinates B σ)
    (hx : zetaThree ∈ Set.range Q.y) (hy : zetaFive ∈ Set.range Q.y)
    (hw : zeta332 ∈ Set.range Q.y) : Prime zeta35 := by
  obtain ⟨i, hi⟩ := hw
  let S := away Q.y i
  have mem (a : P) (ha : a ∈ Set.range Q.y) (hne : a ≠ zeta332) : a ∈ S := by
    obtain ⟨j,rfl⟩ := ha
    have hji : j ≠ i := fun e => hne ((congrArg Q.y e).trans hi)
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j,hji,rfl⟩)
  have ht : tau ∈ S := Algebra.subset_adjoin (Set.mem_insert _ _)
  have h3 := mem _ hx zetaThree_ne_zeta332
  have h5 := mem _ hy zetaFive_ne_zeta332
  have e := weight_eight_odd
  rw [← hi] at e
  exact Q.prime_weight_eight i (S.sub_mem
    (S.sub_mem (S.mul_mem (S.algebraMap_mem _) (S.pow_mem ht 8))
      (S.mul_mem (S.mul_mem (S.algebraMap_mem _) (S.pow_mem ht 2)) (S.pow_mem h3 2)))
    (S.mul_mem (S.mul_mem (S.natCast_mem 1800) h3) h5)) e

end Numbers
end PeriodFactor
