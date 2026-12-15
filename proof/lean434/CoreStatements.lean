import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchDefs
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Defs
import OAI.NumberTheory.Transcendence.Exponential.CM.Type

/-! Statements shared by the geometric specialization and the numerical adapter. -/
noncomputable section
namespace NumericalBridge.Upstream
open NumberField Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.Exponential

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

abbrev KZring := OAI.NumberTheory.Transcendence.KZ.periodRing

def Entries {ι : Type} [DecidableEq ι] [Fintype ι] (X : HSys ι) : Prop :=
  ∀ i j, (X.P⁻¹).val i j ∈ KZring

def Capture (p : RSys.Pred qbar HT) : Prop :=
  ∀ S : Subalgebra qbar ℂ, (∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n]
    (X : HSys n), p X → X.F id 0 = ⊤ → Entries X → ∀ i j, (X.P⁻¹).val i j ∈ S) →
  KZring ≤ S

/-- The comparison object is cohomological. Its dual carries the marked action. -/
def Marking {ι : Type} [DecidableEq ι] [Fintype ι]
    {K : IntermediateField ℚ qbar} (Y : HSys ι) (m : CMType K) : Prop :=
  ∃ (b : Module.Basis ι ℚ K) (J : Matrix ι ι ℝ), m.Pure J b ∧
    ∀ t : HT, (Y.dual.T t).val =
      (((t.1 : ℂ)⁻¹ + (t.2 : ℂ)⁻¹) / 2) • (1 : Matrix ι ι ℂ) +
      (((t.1 : ℂ)⁻¹ - (t.2 : ℂ)⁻¹) / (2 * Complex.I)) • J.map Complex.ofReal

def AllCM (p : RSys.Pred qbar HT) : Prop :=
  ∀ K : IntermediateField ℚ qbar, ∀ [NumberField K] [IsCMField K],
    ∀ m : CMType K, ∃ (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι)
      (Y : HSys ι), p Y ∧ Entries Y ∧ Marking Y m

structure Core (p : RSys.Pred qbar HT) : Prop where
  tensor : p.TensorClosed
  comparison : ∀ ⦃ι : Type⦄ [DecidableEq ι] [Fintype ι] (X : HSys ι), p X → X.ArchComparison
  capture : Capture p
  cm : AllCM p

end NumericalBridge.Upstream
