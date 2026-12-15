import Connectors
import SegmentKummer
import BinaryPath
import BinaryODE
import CoreAdapter

/-! From path-space data to all three numerical path obligations. -/
noncomputable section
namespace NumericalBridge.Segment
open OAI.NumberTheory.Transcendence Curves Curves.Series Groups MixedTate
open PeriodFactor.Numbers
open Depth
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 4500
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P : RSys.Pred qbar HT}
  {p : ι ↪ ℂ} {T : Traverse ι Pt} {n : ℕ}

/-- The actual empty column has the required simplex integral. -/
theorem Laws.word (H : Laws P p T) (alg : ∀ i, IsAlgebraic ℚ (p i))
    (clear : ∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, (t:ℂ) ≠ p i)
    (u : Fin (n+1) → ι) (ends : allowedEnds (p ∘ u)) :
    Nonempty (SegmentMatrix P n (segmentValue 0 1 (p ∘ u))) := by
  obtain ⟨A,hA,hz,F,hF⟩ := H.straight clear
  obtain ⟨C,hc,bC,hM⟩ := H.adapt alg hA (n+1)
  have ha := H.shuffle hA
  have bA : Bounded A := straight_mem p alg clear ha hz hF
  let j : Curves.Word ι (n+1) := ⟨(List.ofFn u).reverse, by simp⟩
  let o : Curves.Word ι (n+1) := ⟨[],Nat.zero_le _⟩
  refine ⟨{ ι := Curves.Word ι (n+1)
            M := adapted A C ha hc (n+1)
            represented := hM
            w := fun r => r.val.length
            degree := fun _ => rfl
            o := o
            j := j
            start := rfl
            finish := by simp [j]
            value := ?_
            gaps := fun r s _ => entry_gap ha hc bA bC r s }⟩
  rw [adapted_entry]
  change tatePeriod ^ ([] : List ι).length * column A C [] (List.ofFn u).reverse = _
  rw [column_nil,List.length_nil,pow_zero,one_mul]
  exact hF.value u (fun i => clear (u i)) ends.1 ends.2

/-- Repetitions are allowed. The finite alphabet is the range of the word. -/
theorem Lines.words (H : Lines P) (w : Fin (n+1) → ℂ) (hw : unitWord w)
    (he : allowedEnds w) : Nonempty (SegmentMatrix P n (segmentValue 0 1 w)) := by
  classical
  let p : Set.range w ↪ ℂ := Function.Embedding.subtype _
  let u : Fin (n+1) → Set.range w := Set.rangeFactorization w
  have alg : ∀ i, IsAlgebraic ℚ (p i) := by
    rintro ⟨_,i,rfl⟩
    exact hw.1 i
  have clear : ∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, (t:ℂ) ≠ p i := by
    rintro ⟨_,i,rfl⟩
    exact hw.2 i
  obtain ⟨T,h⟩ := H p alg
  exact h.word alg clear u he
/-- The one-letter case needs only the degree-one projection. -/
theorem Lines.line (H : Lines P) (cl : P.TensorClosed) : UnitKummer P := by
  intro w hw he
  let p : Fin 1 ↪ ℂ := ⟨w,fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨T,h⟩ := H p hw.1
  obtain ⟨A,hA,_,F,hF⟩ := h.straight hw.2
  obtain ⟨C,hc,_,hM⟩ := h.adapt hw.1 hA 1
  have hval : A [0] = segmentValue 0 1 w := by
    have hv := hF.value (d := 0) id hw.2 he.1 he.2
    rw [List.ofFn_succ,List.ofFn_zero,List.reverse_singleton] at hv
    exact hv
  rw [← hval]
  exact (represented_iff cl _).mpr (kummer cl A C (h.shuffle hA) hc
    ((represented_iff cl _).mp hM) 0)

/-- At the two poles the adapted frame is forced by admissible coefficients
and the two vanishing singleton values. -/
theorem Lines.path (H : Lines P) (n : ℕ) :
    Represented P (Ordinary.adapted n) := by
  let p : Bool ↪ ℂ := ⟨Ordinary.pole,by
    intro i j e
    cases i <;> cases j <;> simp_all [Ordinary.pole]⟩
  have alg (i : Bool) : IsAlgebraic ℚ (p i) := by
    cases i
    · exact isAlgebraic_zero
    · exact isAlgebraic_one
  obtain ⟨T,h⟩ := H p alg
  have clear : ∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, (t:ℂ) ≠ p i := by
    intro i t ht
    cases i
    · change (t:ℂ) ≠ 0
      simpa using ht.1.ne'
    · change (t:ℂ) ≠ 1
      simpa using ht.2.ne
  obtain ⟨A,hA,z,F,hF⟩ := h.straight clear
  have e := Ordinary.numerical_of_ode (h.shuffle hA)
    (fun i => z i (by cases i; exact Or.inl rfl; exact Or.inr rfl)) hF
  rw [e] at hA
  obtain ⟨M,hm,hd,hb⟩ := h.frame n
  exact binary_path T startPt endPt hA
    (fun i => h.loop n i _ (by cases i <;> rfl)) M hm hd hb

end NumericalBridge.Segment

namespace NumericalBridge
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
open Segment Upstream

theorem finite_of_geometry {p : RSys.Pred qbar HT} (C : Core p) (L : Lines p) :
    FiniteSource p :=
  C.finiteSource (L.line C.tensor) (fun n => L.path (n+1)) (fun _ w => L.words w)

theorem hasFiniteSource_of_geometry : (∃ p : RSys.Pred qbar HT, Core p ∧ Lines p) → HasFiniteSource := by
  rintro ⟨p,C,L⟩
  exact ⟨p,finite_of_geometry C L⟩

end NumericalBridge

#print axioms NumericalBridge.Segment.Lines.words
#print axioms NumericalBridge.Segment.Lines.line
#print axioms NumericalBridge.Segment.Lines.path
#check NumericalBridge.finite_of_geometry
#print axioms NumericalBridge.finite_of_geometry
#check NumericalBridge.hasFiniteSource_of_geometry
#print axioms NumericalBridge.hasFiniteSource_of_geometry
