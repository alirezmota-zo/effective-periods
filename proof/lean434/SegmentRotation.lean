import SegmentRegular

/-! # Coefficients of a change of tangent at the origin

At most one letter lies above the origin. Thus a nonempty coefficient
either vanishes or is a divided power of a single logarithm.
-/
noncomputable section
namespace NumericalBridge.Segment
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence
open Curves Curves.Series
variable {ι : Type} {L : Words ℂ ι}

theorem rotation_mem (p : ι ↪ ℂ) (hs : IsShuffle L)
    (he : ∀ i, IsAlgebraic ℚ (Complex.exp (L [i])))
    (hz : ∀ w i, i ∈ w → p i ≠ 0 → L w = 0) (w : List ι) :
    L w ∈ lowerWeights {(tau:ℂ)} (raw true) w.length := by
  rcases eq_or_ne w [] with rfl|hne
  · rw [hs.nil]
    exact one_mem _
  by_cases vanish : L w = 0
  · rw [vanish]
    exact zero_mem _
  have hp (i : ι) (hi : i ∈ w) : p i = 0 :=
    Classical.byContradiction fun h => vanish (hz w i hi h)
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil w hne
  have hw : w = List.replicate w.length i :=
    List.eq_replicate_length.mpr fun j hj => p.injective ((hp j hj).trans (hp i hi).symm)
  let S := lowerWeights {(tau:ℂ)} (raw true) w.length
  have hr : L [i] ∈ raw true 0 := Or.inl ⟨rfl,he i⟩
  have hL : L [i] ∈ S := Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.mpr
    ⟨0,Set.mem_iUnion.mpr ⟨List.length_pos_of_ne_nil hne,hr⟩⟩))
  have nn : (w.length.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply (S.toSubmodule.smul_mem_iff nn).mp
  have hf := hs.factorial_mul_replicate i w.length
  rw [← hw] at hf
  rw [Algebra.smul_def,map_natCast,hf]
  exact S.pow_mem hL _

end NumericalBridge.Segment
#print axioms NumericalBridge.Segment.rotation_mem
