import KZNumerical
import SegmentBetti

/-! # Binary tangential frame from the two endpoint loops

The normalized series is fixed by the numerical definition. The left
connector is the empty traversal, obtained by following the given path
and then its reversal. The right connector is the path itself.
-/
noncomputable section
namespace NumericalBridge.Segment
open OAI.NumberTheory.Transcendence
open Curves Curves.Series MixedTate Groups
open Depth
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

theorem unit_shuffle {ι : Type} : IsShuffle (1 : Words ℂ ι) where
  nil := by simp
  shuffle u v := by cases u <;> cases v <;> simp [shuffleSum_cons_cons]

def binaryArms : Bool → Words ℂ Bool
  | false => 1
  | true => Ordinary.numerical

theorem binary_shuffle (i : Bool) : IsShuffle (binaryArms i) := by
  cases i
  · exact unit_shuffle
  · exact Ordinary.numerical_shuffle

theorem binary_gen : gen binaryArms = KZBridge.gen Ordinary.numerical := by
  have he : antipode (1 : Words ℂ Bool) = 1 := by
    ext l
    cases l <;> simp
  funext i
  cases i
  · simp [gen,binaryArms,he,KZBridge.gen]
  · rfl

theorem binary_frame (n : ℕ) :
    adapted Ordinary.numerical binaryArms Ordinary.numerical_shuffle binary_shuffle n =
      Ordinary.adapted n := by
  apply TMatrix.ext
  · rfl
  apply Units.ext
  ext i j
  rw [adapted_entry, Ordinary.adapted_entry, column, KZBridge.column, binary_gen]

theorem binary_path {E : Type} {p : RSys.Pred qbar HT} {n : ℕ}
    (T : Traverse Bool E) (s t : E) (hA : Ordinary.numerical ∈ T.visit s t)
    (hi : ∀ i : Bool, ∃ W ∈ T.visit (if i then t else s) (if i then t else s),
      cut n W = IsNilpotent.exp (tatePeriod • (X i : TWords ℂ Bool n)))
    (M : TMatrix (Curves.Word Bool n)) (hm : p M.toSys)
    (hd : ∀ i, M.deg i = ↑i.val.length)
    (hb : ∀ W ∈ T.visit s t, (cut n W).coeff ∈ bettiSpace M) :
    Represented p (Ordinary.adapted n) := by
  let r (i : Bool) := if i then t else s
  have hc (i : Bool) : binaryArms i ∈ T.visit s (r i) := by
    cases i
    · change (1 : Words ℂ Bool) ∈ T.visit s s
      rw [← Ordinary.numerical_shuffle.antipode_mul]
      exact T.join (T.rev hA) hA
    · exact hA
  have h := T.betti_eq Ordinary.numerical_shuffle binary_shuffle hA hc hi M hb
  rw [binary_frame] at h
  exact ⟨M,hm,h.symm.le,funext hd⟩

end NumericalBridge.Segment

#print axioms NumericalBridge.Segment.binary_frame
#print axioms NumericalBridge.Segment.binary_path
