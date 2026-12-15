import CountableTarget
import EntryCapture

/-! # A source-level criterion for the unchanged numerical target -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion OddReflection Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Exponential
open EulerGap Depth.Ordinary NumberField
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 340000

structure Realization (p : RSys.Pred qbar HT) : Prop where
  tensor : p.TensorClosed
  comparison : ∀ ⦃ι : Type⦄ [DecidableEq ι] [Fintype ι] (X : RSys qbar HT ι), p X → X.ArchComparison
  reverse : ∀ ⦃ι : Type⦄ [DecidableEq ι] [Fintype ι] (X : RSys qbar HT ι), p X →
    X.F id 0 = ⊤ → effective X
  capture : ∀ S : Subalgebra k ℂ, (∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n]
      (X : RSys qbar HT n), p X → X.F id 0 = ⊤ → ∀ i j, (X.P⁻¹).val i j ∈ S) →
    generators ⊆ (S : Set ℂ)
  cm : ∀ K : IntermediateField ℚ k, ∀ [NumberField K] [IsCMField K],
    ∀ m : CMType K, ∃ (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι)
      (X : RSys qbar HT ι), p X ∧ CMGeometry.Models X m
  log : ∀ x : ℂ, IsAlgebraic ℚ (Complex.exp x) → p (TMatrix.step 0 x).toSys
  path : ∀ n : ℕ, p (Depth.Ordinary.adapted (n+1)).toSys
  segment : ∀ n x, x ∈ segmentsAt (n+1) → Nonempty (GeoRow p true n x)

variable {p : RSys.Pred qbar HT}
def Realization.geometry (D : Realization p) : Geometry p where
  tensor := D.tensor
  comparison := D.comparison
  reverse := D.reverse
  single x := by
    obtain ⟨ι,dec,fin,X,hp,hf,he⟩ := capture_periods_without_comparison D.tensor
      (fun S hs => Algebra.adjoin_le (D.capture S hs)) x
    exact ⟨{ ι := ι, X := X, stage := Arch.Stage.of_filtration D.tensor D.comparison hp hf },
      hp,he⟩
  cm K _ _ m := by
    obtain ⟨ι,dec,fin,X,hp,hm⟩ := D.cm K m
    exact ⟨{ ι := ι, X := X, stage := hm.stage D.tensor D.comparison hp },hp,hm⟩
  log := D.log
  path := D.path
  segment := fun n x hx => Classical.choice (D.segment n x hx)

def HasRealization : Prop := ∃ p : RSys.Pred qbar HT, Realization p

theorem target_of_realization : HasRealization → Target := by
  rintro ⟨_,H⟩
  exact H.geometry.target
end NumericalBridge
#check NumericalBridge.target_of_realization
#print axioms NumericalBridge.target_of_realization
