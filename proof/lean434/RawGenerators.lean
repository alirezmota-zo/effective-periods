import PeriodFactor.HarmonicChoice
import PeriodFactor.HarmonicFrame
import PeriodFactor.Target

/-! # Positive-weight generators for both numerical algebras

The stage index starts at zero. Stage s contains generators of weight
s+1. An empty path word contributes 1, so no stage is needed for it.
All complex logarithm branches with algebraic exponential are retained.
-/
noncomputable section
namespace PeriodFactor.Numbers
open MeasureTheory

def raw (big : Bool) (s : ℕ) : Set ℂ :=
  {v | (s = 0 ∧ IsAlgebraic ℚ (Complex.exp v)) ∨
    (∃ (d : ℕ) (n : Fin (d+1) → ℕ), (∀ i, 0 < n i) ∧ 1 < n (Fin.last d) ∧
      (∑ i, n i) = s+1 ∧ v = mzv n) ∨
    (big = true ∧ v ∈ segmentsAt (s+1))}

def baseAlg (big : Bool) : Subalgebra k ℂ :=
  if big then iterated else zetaLog

theorem empty_segment (a b : ℂ) (w : Fin 0 → ℂ) : segmentValue a b w = 1 := by
  have h : simplex 0 0 1 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact ⟨fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩
  rw [segmentValue,h,setIntegral_univ,Measure.volume_pi_eq_dirac (fun _ : Fin 0 => (0:ℝ)),
    integral_dirac]
  simp [segmentKernel]

theorem base_le (big : Bool) : baseAlg big ≤ P := by
  cases big
  · exact zetaLog_le
  · exact iterated_le

theorem raw_base (big : Bool) (s : ℕ) : raw big s ⊆ baseAlg big := by
  have h : zetaLog ≤ baseAlg big := by
    cases big
    · exact le_rfl
    · exact zetaLog_le_iterated
  rintro v (⟨_,hv⟩ | ⟨d,n,hp,hl,_,hv⟩ | ⟨rfl,hv⟩)
  · exact h (Algebra.subset_adjoin (s := zetaLogValues) (Or.inr (Or.inl hv)))
  · exact h (Algebra.subset_adjoin (s := zetaLogValues) (Or.inr (Or.inr ⟨d,n,hp,hl,hv⟩)))
  · exact Algebra.subset_adjoin (s := zetaLogValues ∪ segmentValues)
      (Or.inr ⟨s+1,hv⟩)

theorem raw_le (big : Bool) (s : ℕ) : raw big s ⊆ P :=
  fun _ hx => base_le big (raw_base big s hx)

theorem raw_eq (big : Bool) :
    Algebra.adjoin k ({(tau:ℂ)} ∪ ⋃ s, raw big s) = baseAlg big := by
  let S := Algebra.adjoin k ({(tau:ℂ)} ∪ ⋃ s, raw big s)
  have stage (s : ℕ) : raw big s ⊆ S :=
    fun _ hx => Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.mpr ⟨s,hx⟩))
  have z : zetaLogValues ⊆ S := by
    rintro v (hv | hl | ⟨d,n,hp,hl,hv⟩)
    · exact Algebra.subset_adjoin (Or.inl (Set.mem_singleton_iff.mpr hv))
    · exact stage 0 (Or.inl ⟨rfl,hl⟩)
    · have hw : 1 ≤ ∑ i, n i :=
        le_trans (hp (Fin.last d)) (Finset.single_le_sum (f := n)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last d)))
      exact stage ((∑ i, n i) - 1)
        (Or.inr (Or.inl ⟨d,n,hp,hl,(Nat.sub_add_cancel hw).symm,hv⟩))
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro v (hv | hv)
    · rw [Set.mem_singleton_iff.mp hv]
      have ht : (tau:ℂ) ∈ zetaLog := Algebra.subset_adjoin (s := zetaLogValues) (Or.inl rfl)
      cases big
      · exact ht
      · exact zetaLog_le_iterated ht
    · obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hv
      exact raw_base big s hs
  · cases big
    · exact Algebra.adjoin_le z
    · change iterated ≤ S
      apply Algebra.adjoin_le
      rintro v (hv | ⟨d,hv⟩)
      · exact z hv
      cases d with
      | zero =>
        obtain ⟨a,b,w,_,_,_,_,_,_,rfl⟩ := hv
        rw [empty_segment]
        exact S.one_mem
      | succ s => exact stage s (Or.inr (Or.inr ⟨rfl,hv⟩))

end PeriodFactor.Numbers

#check PeriodFactor.Numbers.raw_eq
#print axioms PeriodFactor.Numbers.raw_eq
#print axioms PeriodFactor.Numbers.raw_le
#print axioms PeriodFactor.Numbers.base_le
