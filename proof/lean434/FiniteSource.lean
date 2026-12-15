import SelectedTower
import EntryEffective

/-! # A comparison criterion using only selected effective systems -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion OddReflection Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Exponential
open EulerGap Depth.Ordinary NumberField
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 340000

variable {p : RSys.Pred qbar HT}

structure FiniteSource (p : RSys.Pred qbar HT) : Prop where
  tensor : p.TensorClosed
  comparison : ∀ ⦃ι : Type⦄ [DecidableEq ι] [Fintype ι] (X : RSys qbar HT ι), p X → X.ArchComparison
  capture : ∀ S : Subalgebra k ℂ, (∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n]
      (X : RSys qbar HT n), p X → X.F id 0 = ⊤ → effective X → ∀ i j, (X.P⁻¹).val i j ∈ S) →
    generators ⊆ (S : Set ℂ)
  cm : ∀ K : IntermediateField ℚ k, ∀ [NumberField K] [IsCMField K],
    ∀ m : CMType K, ∃ (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι)
      (X : RSys qbar HT ι), p X ∧ effective X ∧ CMGeometry.Models X m
  line : UnitKummer p
  path : ∀ n : ℕ, Represented p (Depth.Ordinary.adapted (n+1))
  longer : ∀ n : ℕ, ∀ w : Fin (n+2) → ℂ, unitWord w → allowedEnds w →
    Nonempty (SegmentMatrix p (n+1) (segmentValue 0 1 w))

def FiniteSource.selected (H : FiniteSource p) : Selected p where
  tensor := H.tensor
  comparison := H.comparison
  single x := by
    obtain ⟨ι,dec,fin,X,hp,hf,heff,he⟩ := capture_effective H.tensor
      (fun S hs => Algebra.adjoin_le (H.capture S hs)) x
    exact ⟨{ ι := ι, X := X, stage := Arch.Stage.of_filtration H.tensor H.comparison hp hf },
      hp,heff,he⟩
  cm K _ _ m := by
    obtain ⟨ι,dec,fin,X,hp,heff,hm⟩ := H.cm K m
    exact ⟨{ ι := ι, X := X, stage := hm.stage H.tensor H.comparison hp },hp,heff,hm⟩
  log := H.line.all H.tensor
  path n := (represented_iff H.tensor _).mp (H.path n)
  longer := H.longer

def HasFiniteSource : Prop := ∃ p : RSys.Pred qbar HT, FiniteSource p

theorem UnitSource.finiteSource (H : UnitSource p) : FiniteSource p where
  tensor := H.tensor
  comparison := H.comparison
  capture S hs := H.capture S (fun _ _ _ X hp hf => hs X hp hf (H.reverse X hp hf))
  cm K _ _ m := by
    obtain ⟨ι,dec,fin,X,hp,hm⟩ := H.cm K m
    exact ⟨ι,dec,fin,X,hp,H.reverse X hp hm.F_zero,hm⟩
  line := H.line
  path := H.path
  longer := H.longer

theorem comparisons_of_finite_source : HasFiniteSource → HasNumericalComparisons := by
  rintro ⟨_,H⟩
  exact H.selected.assemble

theorem target_of_finite_source : HasFiniteSource → Target :=
  fun h => target_of_finite_comparisons (comparisons_of_finite_source h)

end NumericalBridge
#print axioms NumericalBridge.UnitSource.finiteSource
#print axioms NumericalBridge.comparisons_of_finite_source
#check NumericalBridge.target_of_finite_source
#print axioms NumericalBridge.target_of_finite_source
