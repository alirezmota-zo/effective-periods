import LogRatios
import KummerAdd
import LogBranch

/-! # Reduction to geometric sources on the unit interval -/
noncomputable section
namespace PeriodFactor.Numbers
open MeasureTheory

theorem log_segment_iff (x : ℂ) : IsAlgebraic ℚ (Complex.exp x) ↔
    ∃ y ∈ segmentsAt 1, ∃ z ∈ segmentsAt 1, ∃ n : ℤ, x = y + z + n * (tau : ℂ) := by
  constructor
  · intro h
    obtain ⟨y,hy,z,hz,e⟩ := log_as_unit_segments h
    exact ⟨y,hy,z,hz,Complex.exp_eq_exp_iff_exists_int.mp e⟩
  rintro ⟨y,hy,z,hz,n,h⟩
  have he : Complex.exp x = Complex.exp (y + z) :=
    Complex.exp_eq_exp_iff_exists_int.mpr ⟨n,h⟩
  rw [he,Complex.exp_add]
  exact (segment_one_log hy).mul (segment_one_log hz)

theorem log_adjoin_eq :
    Algebra.adjoin k ({(tau:ℂ)} ∪ {x | IsAlgebraic ℚ (Complex.exp x)}) =
    Algebra.adjoin k ({(tau:ℂ)} ∪ segmentsAt 1) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (hx|hx)
    · exact Algebra.subset_adjoin (Or.inl hx)
    obtain ⟨y,hy,z,hz,n,rfl⟩ := (log_segment_iff x).mp hx
    let A := Algebra.adjoin k ({(tau:ℂ)} ∪ segmentsAt 1)
    exact A.add_mem (A.add_mem (Algebra.subset_adjoin (Or.inr hy))
      (Algebra.subset_adjoin (Or.inr hz))) (A.mul_mem (A.intCast_mem n)
        (Algebra.subset_adjoin (Or.inl rfl)))
  exact Algebra.adjoin_mono (Set.union_subset_union Set.Subset.rfl
    (fun _ hx => segment_one_log hx))

end PeriodFactor.Numbers
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion OddReflection Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Exponential
open EulerGap Depth.Ordinary NumberField
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 340000

variable {p : RSys.Pred qbar HT}

def UnitKummer (p : RSys.Pred qbar HT) : Prop :=
  ∀ w : Fin 1 → ℂ, unitWord w → allowedEnds w →
    Represented p (TMatrix.step 0 (segmentValue 0 1 w))

theorem UnitKummer.all (h : UnitKummer p) (cl : p.TensorClosed)
    (x : ℂ) (hx : IsAlgebraic ℚ (Complex.exp x)) : p (TMatrix.step 0 x).toSys := by
  have step (y : ℂ) (hy : y ∈ segmentsAt 1) : p (TMatrix.step 0 y).toSys := by
    obtain ⟨w,hw,he,rfl⟩ := (segmentsAt_admissible (d:=0) y).mp hy
    exact (represented_iff cl _).mp (h _ hw he)
  obtain ⟨y,hy,z,hz,e⟩ := log_as_unit_segments hx
  exact kummer_branch cl e (kummer_add cl (step y hy) (step z hz))

theorem unitKummer_iff (cl : p.TensorClosed) : UnitKummer p ↔
    ∀ x : ℂ, IsAlgebraic ℚ (Complex.exp x) → p (TMatrix.step 0 x).toSys := by
  refine ⟨fun h => h.all cl,fun h w hw he => (represented_iff cl _).mpr (h _ ?_)⟩
  exact segment_one_log ((segmentsAt_admissible (d:=0) _).mpr ⟨w,hw,he,rfl⟩)

/-- A second sufficient comparison criterion. Every geometric condition here
is imposed on a finite system. No countable compatibility is assumed. -/
structure UnitSource (p : RSys.Pred qbar HT) : Prop where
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
  line : UnitKummer p
  path : ∀ n : ℕ, Represented p (Depth.Ordinary.adapted (n+1))
  longer : ∀ n : ℕ, ∀ w : Fin (n+2) → ℂ, unitWord w → allowedEnds w →
    Nonempty (SegmentMatrix p (n+1) (segmentValue 0 1 w))

theorem UnitSource.realization (H : UnitSource p) : Realization p where
  tensor := H.tensor
  comparison := H.comparison
  reverse := H.reverse
  capture := H.capture
  cm := H.cm
  log := H.line.all H.tensor
  path n := (represented_iff H.tensor _).mp (H.path n)
  segment n x hx := by
    cases n with
    | zero =>
      have he := segment_one_log hx
      exact ⟨row_of_log H.tensor x he ((represented_iff H.tensor _).mpr
        (H.line.all H.tensor _ he))⟩
    | succ n =>
      obtain ⟨w,hw,he,rfl⟩ := (segmentsAt_admissible (d:=n+1) x).mp hx
      exact ⟨(H.longer n w hw he).some.row H.tensor⟩

def HasUnitSource : Prop := ∃ p : RSys.Pred qbar HT, UnitSource p

theorem comparisons_of_unit_source : HasUnitSource → HasNumericalComparisons := by
  rintro ⟨_,H⟩
  exact H.realization.geometry.assemble

theorem target_of_unit_source : HasUnitSource → Target :=
  fun h => target_of_finite_comparisons (comparisons_of_unit_source h)

end NumericalBridge
#print axioms PeriodFactor.Numbers.log_segment_iff
#print axioms PeriodFactor.Numbers.log_adjoin_eq
#print axioms NumericalBridge.unitKummer_iff
#print axioms NumericalBridge.comparisons_of_unit_source
#check NumericalBridge.target_of_unit_source
#print axioms NumericalBridge.target_of_unit_source
