import BettiRows

/-! # Effective period entries of the three named comparison matrices -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers OddReflection Matrix EulerGap Depth.Ordinary
open OAI.NumberTheory.Transcendence
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000

theorem diagonal_effective {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) {A : Matrix ι ι ℂ} (ha : ∀ i j, A i j ∈ P) (i j : ι) :
    (MixedOrbit.D d * A) i j ∈ P := by
  rw [MixedOrbit.D,diagonal_mul]
  exact P.mul_mem (P.pow_mem tau.property _) (ha i j)

theorem logB_effective (i j : Fin 2) : logB i j ∈ P := by
  change (MixedOrbit.D w₂ * N₂ (logTwo:ℂ)) i j ∈ P
  refine diagonal_effective _ ?_ i j
  intro a b
  fin_cases a <;> fin_cases b
  · exact P.one_mem
  · exact logTwo.property
  · exact P.zero_mem
  · exact P.one_mem

theorem zetaB_effective (i j : Fin 3) : zetaB i j ∈ P := by
  change (MixedOrbit.D w * OddReflection.N (zetaThree:ℂ) (zetaFive:ℂ)
    (-(zeta35:ℂ)/5)) i j ∈ P
  refine diagonal_effective _ ?_ i j
  intro a b
  fin_cases a <;> fin_cases b
  · exact P.one_mem
  · exact zetaThree.property
  · change -(zeta35:ℂ)/5 ∈ P
    rw [div_eq_mul_inv]
    have h : IsAlgebraic ℚ (5:ℂ) := by
      simpa using (isAlgebraic_nat (R := ℚ) (A := ℂ) 5)
    exact P.mul_mem (P.neg_mem zeta35.property) (algebraic_mem h.inv)
  · exact P.zero_mem
  · exact P.one_mem
  · exact zetaFive.property
  · exact P.zero_mem
  · exact P.zero_mem
  · exact P.one_mem

theorem signed_effective (n : ℕ) (i j : Curves.Word Bool n) :
    (MixedOrbit.D (deg (n := n)) * signedN n) i j ∈ P :=
  diagonal_effective (A := signedN n) deg (fun a b => base_le false (signed_entries a b false)) i j

#print axioms logB_effective
#print axioms zetaB_effective
#print axioms signed_effective
end NumericalBridge
