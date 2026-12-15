import PeriodFactor.HarmonicLower
import PeriodFactor.HarmonicBasel
import PeriodFactor.HarmonicBounds
import PeriodFactor.HarmonicAxis
import PeriodFactor.HarmonicGenerators

/-! Numerical triangular substitution on the effective period ring.
Indices in the names are in increasing denominator order. -/
noncomputable section
namespace PeriodFactor.Numbers
open Harmonic

def zeta32 : P :=
  ⟨(Z [2,3] : ℂ), zetaLog_le (Z_mem_zetaLog (good_adm (by decide)))⟩

def zeta332 : P :=
  ⟨(Z [2,3,3] : ℂ), zetaLog_le (Z_mem_zetaLog (good_adm (by decide)))⟩

theorem zeta32_mzv : (zeta32 : ℂ) = mzv ([3,2] : List ℕ).get :=
  Z_mzv (u := [2,3]) (good_adm (by decide))

theorem zeta332_mzv : (zeta332 : ℂ) = mzv ([3,3,2] : List ℕ).get :=
  Z_mzv (u := [2,3,3]) (good_adm (by decide))

theorem zetaThree_ne_zeta332 : zetaThree ≠ zeta332 := by
  intro h
  have e : (Z [3] : ℂ) = (Z [2,3,3] : ℂ) := Z_three.trans (congrArg P.val h)
  exact Z332_lt_three.ne' (Complex.ofReal_injective e)

theorem zeta32_ne_zeta332 : zeta32 ≠ zeta332 := by
  intro h
  exact Z332_lt_32.ne' (Complex.ofReal_injective (congrArg P.val h))

def hoffmanLower (t x y : P) : P :=
  algebraMap k P (793 / 1451520) * t ^ 8 +
  algebraMap k P (50 / 3) * t ^ 2 * x ^ 2 - 400 * x * y

theorem hoffman_eight :
    200 * zeta332 + 540 * zeta35 = hoffmanLower tau zetaThree zeta32 := by
  have e := compact_eight
  rw [Z_basel] at e
  apply Subtype.ext
  change 200 * (Z [2,3,3] : ℂ) + 540 * (zeta35 : ℂ) =
    algebraMap k ℂ (793 / 1451520) * (tau : ℂ) ^ 8 +
    algebraMap k ℂ (50 / 3) * (tau : ℂ) ^ 2 * (zetaThree : ℂ) ^ 2 -
      400 * (zetaThree : ℂ) * (Z [2,3] : ℂ)
  rw [e,map_div₀,map_div₀,map_ofNat,map_ofNat,map_ofNat,map_ofNat]
  ring

theorem hoffmanLower_mem (U : Subalgebra k P) {t x y : P}
    (ht : t ∈ U) (hx : x ∈ U) (hy : y ∈ U) : hoffmanLower t x y ∈ U :=
  U.sub_mem (U.add_mem (U.mul_mem (U.algebraMap_mem _) (U.pow_mem ht 8))
    (U.mul_mem (U.mul_mem (U.algebraMap_mem _) (U.pow_mem ht 2)) (U.pow_mem hx 2)))
    (U.mul_mem (U.mul_mem (U.natCast_mem 400) hx) hy)

theorem Coordinates.prime_zeta35 {σ : Type} {B : Subalgebra k ℂ} (Q : Coordinates B σ)
    (hx : zetaThree ∈ Set.range Q.y) (hy : zeta32 ∈ Set.range Q.y)
    (hw : zeta332 ∈ Set.range Q.y) : Prime zeta35 := by
  obtain ⟨i, hi⟩ := hw
  have away_mem (a : P) (ha : a ∈ Set.range Q.y) (hne : a ≠ zeta332) :
      a ∈ away Q.y i := by
    obtain ⟨j,rfl⟩ := ha
    have hji : j ≠ i := fun e => hne ((congrArg Q.y e).trans hi)
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j,hji,rfl⟩)
  apply Q.prime_weight_eight i (hoffmanLower_mem _
    (Algebra.subset_adjoin (Set.mem_insert _ _)) (away_mem _ hx zetaThree_ne_zeta332)
    (away_mem _ hy zeta32_ne_zeta332))
  rw [hi]
  exact hoffman_eight

end PeriodFactor.Numbers
