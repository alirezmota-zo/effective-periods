import FrameFamily
import PairMember
import EightMember
import PeriodFactor.TateWeights
import PeriodFactor.Numerical

/-! # From isolated members of a common comparison class to prime elements -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman (FreeGenerators PiOddIndependent)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000

variable {I : Type*} (p : RSys.Pred qbar I)
def Member {ι : Type} [DecidableEq ι] [Fintype ι] (M : Matrix ι ι ℂ) : Prop :=
  ∃ Y : RSys qbar I ι, p Y ∧ (Y.P⁻¹).val = M

namespace FrameFamily
variable {p} (F : FrameFamily p)
include F

theorem pair {t y : P} (L : Member p !![(t:ℂ),0;(y:ℂ),1]) :
    PairCover t y ∧ HasRealPair t y := by
  obtain ⟨Y,hY,e⟩ := L
  constructor
  · intro a b c
    obtain ⟨_,_,_,X,hX,eff,cap⟩ := F.capture a b c
    obtain ⟨B,_,inc⟩ := pair_member X Y (t := t) (y := y) e
      (F.comparison _ (F.closed.sum hX hY)) eff
    exact ⟨B,fun w hw => inc (cap w hw)⟩
  · obtain ⟨B,hB,_⟩ := pair_member (RSys.unit qbar I) Y (t := t) (y := y) e
      (F.comparison _ (F.closed.sum F.closed.unit hY)) eff_unit
    exact ⟨B,hB⟩

theorem ternary (C : Member p blockEight) : TernaryCover := by
  obtain ⟨Y,hY,e⟩ := C
  intro a b c
  obtain ⟨_,_,_,X,hX,eff,cap⟩ := F.capture a b c
  obtain ⟨B,inc⟩ := eight_member X Y e (F.comparison _ (F.closed.sum hX hY)) eff
  exact ⟨B,fun w hw => inc (cap w hw)⟩

theorem prime_log (L : Member p logBlock) : Prime logTwo := by
  obtain ⟨h,r⟩ := F.pair (t := tau) (y := logTwo) L
  exact logTwo_prime_real h r

theorem prime_three (Z : Member p !![((tau^3:P):ℂ),0;(zetaThree:ℂ),1])
    (h : Transcendental ℚ (riemannZeta 3)) : Prime zetaThree := by
  obtain ⟨u,v⟩ := F.pair (t := tau^3) (y := zetaThree) Z
  exact (zetaThree_prime_iff u v).mpr h

theorem primes_odd (L : Member p logBlock) (C : Member p blockEight) (H : PiOddIndependent) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo ∧ Prime zetaFive := by
  obtain ⟨u,v⟩ := F.pair (t := tau) (y := logTwo) L
  exact four_from_source H (F.ternary C) u v

theorem primes_free (L : Member p logBlock) (C : Member p blockEight) (H : FreeGenerators) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo ∧ Prime zetaFive := by
  obtain ⟨u,v⟩ := F.pair (t := tau) (y := logTwo) L
  obtain ⟨B⟩ := block_from_source H
  exact B.four_primes (F.ternary C) u v

theorem length (C : Member p blockEight) (H : FreeGenerators) (W : TateWeights) :
    TwentyTwo := by
  obtain ⟨B⟩ := block_from_source H
  exact twentyTwo_of_degree W.system.toDegree W.system.split_tate
    ((F.ternary C).primeThree B.lower.1)

end FrameFamily
end NumericalBridge

#check NumericalBridge.FrameFamily.exact_capture
#check NumericalBridge.FrameFamily.prime_log
#check NumericalBridge.FrameFamily.prime_three
#check NumericalBridge.FrameFamily.primes_odd
#check NumericalBridge.FrameFamily.primes_free
#check NumericalBridge.FrameFamily.length
#print axioms NumericalBridge.FrameFamily.primes_free
#print axioms NumericalBridge.FrameFamily.length
