import SegmentODE
import KZCanonical

/-! # Binary specialization to the convergent Hoffman series

For every admissible binary word this identifies the value from the
regularized shuffle character with the actual integral over a simplex. -/
noncomputable section

namespace NumericalBridge.Depth.Ordinary
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence Curves MixedTate EDS Hoffman
open Set Filter Topology

def pole (b : Bool) : ℂ := if b then 1 else 0

theorem starts_endY {w : List Bool} (hs : StartsRegular pole w) : EndY w := by
  obtain ⟨i,hi,hn⟩ := hs
  intro he
  have e := Option.some.inj (hi.symm.trans he)
  simp [e,pole] at hn

theorem isODE : SegmentODE pole V numerical where
  nil t _ := V_nil t
  deriv i l hs _ ht := V_deriv i l (starts_endY hs) ht
  zero _ _ hs := v_zero (starts_endY hs)
  one i l hs hi := by
    have h : EDS.Admissible (i :: l) := ⟨starts_endY hs, by
      cases i
      · simp
      · simp [pole] at hi⟩
    rw [numerical_apply, regular_eq h]
    exact v_one h

theorem numerical_segment {d : ℕ} (w : Fin (d+1) → Bool)
    (h₀ : w 0 = true) (h₁ : w (Fin.last d) = false) :
    numerical (List.ofFn w).reverse = segmentValue 0 1 (pole ∘ w) := by
  apply isODE.value
  · intro i t ht
    cases w i
    · simpa [pole] using ht.1.ne'
    · simpa [pole] using ht.2.ne
  · simp [h₀, pole]
  · simp [h₁, pole]

end NumericalBridge.Depth.Ordinary
#print axioms NumericalBridge.Depth.Ordinary.isODE
#print axioms NumericalBridge.Depth.Ordinary.numerical_segment
