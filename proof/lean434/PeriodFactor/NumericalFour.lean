import PeriodFactor.EightIndependence

/-! # Use just one scaling pair, with ternary closure elsewhere -/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion LocalEight
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 160000

def EightBlock.forget (F : EightBlock) : TernaryEight where
  ix := F.ix
  B := F.B
  unit := F.O.unit
  effective := F.effective
  ternary := F.O.ternary
  i := F.e 0
  m := F.e 1
  j := F.e 2
  im := F.e.injective.ne (by decide)
  ji := F.e.injective.ne (by decide)
  jm := F.e.injective.ne (by decide)
  rows := F.triangular
  first := F.entry 0 0
  second := F.entry 1 1
  middle := F.entry 1 0
  last := F.entry 2 1
  corner := F.entry 2 0

theorem EightCover.ternary (V : EightCover) : TernaryCover := by
  intro a b c
  obtain ⟨F,h⟩ := V a b c
  exact ⟨F.forget,h⟩

theorem EightCover.primes (V : EightCover) :
    Prime zetaThree ∧ Prime zetaFive ∧ Prime zeta35 := by
  obtain ⟨F,_⟩ := V 0 0 0
  exact V.ternary.primes F.lower.1 F.lower.2

theorem EightCover.four (V : EightCover) (L : PairCover tau logTwo) (R : HasRealPair tau logTwo) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo ∧ Prime zetaFive := by
  obtain ⟨F,_⟩ := V 0 0 0
  exact F.four_primes V.ternary L R

theorem four_of_odd (V : TernaryCover) (L : PairCover tau logTwo) (R : HasRealPair tau logTwo)
    (H : AlgebraicIndependent k (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2*n+3))) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo ∧ Prime zetaFive := by
  have he : AlgebraicIndependent k (fun i : Option ℕ =>
      i.elim (Real.pi : ℂ) (fun n => riemannZeta (2*n+3))) := by
    convert H using 1
    funext i
    cases i <;> rfl
  exact V.four (odd_lower he).1 (odd_lower he).2 L R

end PeriodFactor.Numbers
