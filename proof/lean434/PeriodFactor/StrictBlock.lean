import PeriodFactor.TriangleOrbit
import PeriodFactor.StrictFour
import PeriodFactor.NumericalFour

/-! # Two separate consequences of the strict numerical generators hypothesis -/
namespace PeriodFactor.Numbers

theorem block_of_strict (H : AlgebraicIndependent k Strict.full) :
    Nonempty EightBlock :=
  block_iff_independent.mpr (four_of_strict H)

theorem primes_of_strict (H : AlgebraicIndependent k Strict.full)
    (T : TernaryCover) (L : PairCover tau logTwo) (R : HasRealPair tau logTwo) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo ∧ Prime zetaFive := by
  obtain ⟨F⟩ := block_of_strict H
  exact F.four_primes T L R

end PeriodFactor.Numbers
