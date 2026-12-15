import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Defs
import PeriodFactor.StrictBlock

/-!
# Source-level test with the upstream statement files

These tests load the actual statement modules, with digests checked by
the driver. The upstream theorem proving FreeGenerators is not imported.
Its proposition appears explicitly as a hypothesis.
-/
namespace NumericalBridge
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Hoffman

theorem exact_family : OAI.NumberTheory.Transcendence.MixedTate.Hoffman.generators = Strict.full := by
  funext i
  cases i with
  | none => rfl
  | some i => cases i <;> rfl

theorem strict_from_source (H : FreeGenerators) : AlgebraicIndependent k Strict.full := by
  rw [← exact_family]
  exact H.2.1

theorem block_from_source (H : FreeGenerators) : Nonempty EightBlock :=
  block_of_strict (strict_from_source H)

theorem four_from_source (H : PiOddIndependent) (T : TernaryCover)
    (L : PairCover tau logTwo) (R : HasRealPair tau logTwo) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo ∧ Prime zetaFive :=
  four_of_odd T L R H

theorem corner_from_source (H : PiOddIndependent) (V : PieceCover) :
    Prime zeta35 :=
  zeta35_prime_of_piece V H
end NumericalBridge

#check NumericalBridge.exact_family
#print axioms NumericalBridge.exact_family
#check NumericalBridge.strict_from_source
#print axioms NumericalBridge.strict_from_source
#check NumericalBridge.block_from_source
#print axioms NumericalBridge.block_from_source
#check NumericalBridge.four_from_source
#print axioms NumericalBridge.four_from_source
#check NumericalBridge.corner_from_source
#print axioms NumericalBridge.corner_from_source
