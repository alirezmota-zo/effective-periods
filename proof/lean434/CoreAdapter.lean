import CoreStatements
import FiniteSource

/-! Exact conversion between geometric statements and the numerical fields. -/
noncomputable section
namespace NumericalBridge.Upstream
open PeriodFactor.Numbers PeriodFactor.FiniteMotion Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Exponential
open Depth.Ordinary NumberField
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

variable {p : RSys.Pred qbar HT}

theorem entries_iff {ι : Type} [DecidableEq ι] [Fintype ι] (X : HSys ι) :
    Entries X ↔ effective X := by
  unfold Entries KZring
  rw [exact_ring]
  exact ⟨fun h l => h l.1 l.2, fun h i j => h (i,j)⟩

theorem marking_iff {ι : Type} [DecidableEq ι] [Fintype ι]
    {K : IntermediateField ℚ k} (Y : HSys ι) (m : CMType K) :
    Marking Y m ↔ CMGeometry.Models Y m := Iff.rfl

theorem capture_iff :
    Capture p ↔ (∀ S : Subalgebra k ℂ, (∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n]
      (X : RSys qbar HT n), p X → X.F id 0 = ⊤ → effective X → ∀ i j, (X.P⁻¹).val i j ∈ S) →
    generators ⊆ (S : Set ℂ)) := by
  constructor
  · intro h S hs
    have e : KZring ≤ S :=
      h S (fun {_} _ _ Y hp hf he => hs Y hp hf ((entries_iff Y).mp he))
    unfold KZring at e
    rw [exact_ring] at e
    exact fun _ hx => e (Algebra.subset_adjoin hx)
  · intro h S hs
    unfold KZring
    rw [exact_ring]
    exact Algebra.adjoin_le (h S (fun {_} _ _ Y hp hf he =>
      hs Y hp hf ((entries_iff Y).mpr he)))

theorem cm_iff :
    AllCM p ↔ (∀ K : IntermediateField ℚ k, ∀ [NumberField K] [IsCMField K],
    ∀ m : CMType K, ∃ (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι)
      (X : RSys qbar HT ι), p X ∧ effective X ∧ CMGeometry.Models X m) := by
  constructor
  · intro h K _ _ m
    obtain ⟨ι,dec,fin,Y,hp,he,hm⟩ := h K m
    exact ⟨ι,dec,fin,Y,hp,(entries_iff Y).mp he,(marking_iff Y m).mp hm⟩
  · intro h K _ _ m
    obtain ⟨ι,dec,fin,Y,hp,he,hm⟩ := h K m
    exact ⟨ι,dec,fin,Y,hp,(entries_iff Y).mpr he,(marking_iff Y m).mpr hm⟩

theorem Core.finiteSource (H : Core p)
    (line : UnitKummer p)
    (path : ∀ n : ℕ, Represented p (Depth.Ordinary.adapted (n+1)))
    (longer : ∀ n : ℕ, ∀ w : Fin (n+2) → ℂ, unitWord w → allowedEnds w →
      Nonempty (SegmentMatrix p (n+1) (segmentValue 0 1 w))) :
    FiniteSource p where
  tensor := H.tensor
  comparison := H.comparison
  capture := capture_iff.mp H.capture
  cm := cm_iff.mp H.cm
  line := line
  path := path
  longer := longer

theorem core_of_finiteSource (H : FiniteSource p) : Core p where
  tensor := H.tensor
  comparison := H.comparison
  capture := capture_iff.mpr H.capture
  cm := cm_iff.mpr H.cm

end NumericalBridge.Upstream
#print axioms NumericalBridge.Upstream.entries_iff
#print axioms NumericalBridge.Upstream.marking_iff
#print axioms NumericalBridge.Upstream.capture_iff
#print axioms NumericalBridge.Upstream.cm_iff
#print axioms NumericalBridge.Upstream.Core.finiteSource
#print axioms NumericalBridge.Upstream.core_of_finiteSource
