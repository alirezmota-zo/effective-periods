import RawGenerators
import SegmentColumns

/-!
# Weight bounds for all normalized entries of a punctured-line comparison

A term at word length d in a series of order m is charged only d-m letters.
Each nonzero convolution term has an exact sum of charges. This argument
requires neither a shuffle hypothesis nor any restrictions on the alphabet.
-/
noncomputable section
namespace NumericalBridge.Segment
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence Curves Curves.Series Groups MixedTate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000
variable {ι : Type} {A B : Words ℂ ι} {C : ι → Words ℂ ι} {m n : ℕ}

theorem weight_mono (h : m ≤ n) :
    lowerWeights {(tau:ℂ)} (raw true) m ≤ lowerWeights {(tau:ℂ)} (raw true) n := by
  apply Algebra.adjoin_mono
  apply Set.union_subset_union Set.Subset.rfl
  exact Set.iUnion_mono fun _ => Set.iUnion_mono' fun hi =>
    ⟨lt_of_lt_of_le hi h,Set.Subset.rfl⟩

/-- Each coefficient lies in the algebra generated through its own weight. -/
def Bounded (A : Words ℂ ι) : Prop :=
  ∀ w : List ι, A w ∈ lowerWeights {(tau:ℂ)} (raw true) w.length

/-- Each coefficient has a weight bound reduced by the designated order. -/
structure ShiftBound (m : ℕ) (A : Words ℂ ι) : Prop where
  order : A.OrderGE m
  mem (w : List ι) : A w ∈ lowerWeights {(tau:ℂ)} (raw true) (w.length - m)

theorem Bounded.shift (ha : Bounded A) : ShiftBound 0 A :=
  ⟨orderGE_zero _,ha⟩

theorem ShiftBound.mul (ha : ShiftBound m A) (hb : ShiftBound n B) :
    ShiftBound (m+n) (A*B) where
  order := ha.order.mul hb.order
  mem w := by
    rw [Series.mul_apply _ _ (by trivial)]
    apply sum_mem
    intro p hp
    have hlen := split_lengths hp
    by_cases h₁ : p.1.length < m
    · rw [ha.order _ h₁,zero_mul]; exact zero_mem _
    by_cases h₂ : p.2.length < n
    · rw [hb.order _ h₂,mul_zero]; exact zero_mem _
    apply Subalgebra.mul_mem
    · exact weight_mono (m := p.1.length - m) (by omega) (ha.mem _)
    · exact weight_mono (m := p.2.length - n) (by omega) (hb.mem _)

theorem Bounded.mul (ha : Bounded A) (hb : Bounded B) : Bounded (A*B) :=
  (ha.shift.mul hb.shift).mem

theorem Bounded.antipode (ha : Bounded A) : Bounded (Series.antipode A) := by
  intro w
  rw [antipode_apply]
  apply Subalgebra.mul_mem
  · exact pow_mem (neg_mem (one_mem _)) _
  · simpa only [List.length_reverse] using ha w.reverse

theorem Bounded.one : Bounded (1 : Words ℂ ι) := by
  intro w
  cases w <;> simp

theorem ShiftBound.letter (i : ι) : ShiftBound 1 (X i : Words ℂ ι) where
  order := orderGE_X _
  mem w := by classical rw [X_apply]; split; exact one_mem _; exact zero_mem _

theorem gen_bound (hc : ∀ i, Bounded (C i)) (i : ι) :
    ShiftBound 1 (gen C i) :=
  ((hc i).antipode.shift.mul (.letter i)).mul (hc i).shift

theorem prod_bound (hc : ∀ i, Bounded (C i)) (l : List ι) :
    ShiftBound l.length (l.map (gen C)).prod := by
  induction l with
  | nil =>
    rw [List.map_nil,List.prod_nil,List.length_nil]
    exact Bounded.one.shift
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,add_comm]
    exact (gen_bound hc i).mul ih

theorem column_bound (ha : Bounded A) (hc : ∀ i, Bounded (C i)) (i : List ι) :
    ShiftBound i.length (column A C i) := by
  simpa only [zero_add,column] using ha.shift.mul (prod_bound hc i)

theorem column_gap (ha : Bounded A) (hc : ∀ i, Bounded (C i)) (i j : List ι) :
    column A C i j ∈ lowerWeights {(tau:ℂ)} (raw true) (j.length - i.length) :=
  (column_bound ha hc i).mem j

theorem entry_gap [DecidableEq ι] [Fintype ι] (ha : IsShuffle A)
    (hc : ∀ i, IsShuffle (C i)) (hA : Bounded A) (hC : ∀ i, Bounded (C i))
    {d : ℕ} (i j : Curves.Word ι d) :
    entryRow (adapted A C ha hc d) i j ∈
      lowerWeights {(tau:ℂ)} (raw true) (j.val.length - i.val.length) := by
  rw [scaled]
  exact column_gap hA hC i.val j.val

end NumericalBridge.Segment
#print axioms NumericalBridge.Segment.Bounded.mul
#print axioms NumericalBridge.Segment.column_gap
#print axioms NumericalBridge.Segment.entry_gap
