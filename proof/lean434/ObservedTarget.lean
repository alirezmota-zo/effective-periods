import ObservedNames
import ObservedMixed
import GeometricTarget

/-! # Arithmetic input consisting of finite comparisons alone

No endomorphisms of P, prime facts, period weights, or tangent values
are fields of this input. Constructing it over the numerical periods is
a substantive further problem.
-/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion Galois Moving Polynomial NumericalBridge.OddReflection
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {I : Type} {A : Blocks I}

structure NumericalComparisons (A : Blocks I) where
  dir : Γ → I
  label : I → Γ
  section_dir : ∀ γ, label (dir γ) = γ
  base : I
  geometry : ∀ j, BlockGeometry (A.R j) dir label
  cm : CMComparisons A label
  mixed : ObservedMixed A base
  logarithm : Observed A base w₂ logB
  linked : Observed A base w zetaB

namespace NumericalComparisons
variable (C : NumericalComparisons A)

def geometric : GeometricBlocks A where
  dir := C.dir
  label := C.label
  section_dir := C.section_dir
  base := C.base
  geometry := C.geometry
  tate := by
    obtain ⟨j,e,h⟩ := A.capture tau
    exact ⟨j,e,h,fun i => (A.entry i j e).symm.trans
      ((congrArg (A.F i) h).trans (C.logarithm.tate i))⟩
  cm := C.cm.left
  mixed := C.mixed.mixed
  named := C.logarithm.names C.linked

theorem resolves :
    ∃ T : I → Grading k P, (∀ i a, ((T i).H a).eval 2 = A.F i a) ∧
      Nonempty TateWeights ∧ MatrixPaths (T C.base) (fun i => (T i).H) ∧
      ThreeResponses (T C.base) (fun i => (T i).H) :=
  C.geometric.resolves

include C in
theorem target : Target := C.geometric.target

end NumericalComparisons

/-- The outstanding existence claim has no parameters outside the existential. -/
def HasNumericalComparisons : Prop :=
  ∃ (I : Type) (A : Blocks I), Nonempty (NumericalComparisons A)

theorem target_of_finite_comparisons : HasNumericalComparisons → Target := by
  rintro ⟨_,_,⟨C⟩⟩
  exact C.target

end PeriodFactor.Numbers

#check PeriodFactor.Numbers.NumericalComparisons.resolves
#print PeriodFactor.Numbers.HasNumericalComparisons
#check PeriodFactor.Numbers.target_of_finite_comparisons
#print axioms PeriodFactor.Numbers.NumericalComparisons.resolves
#print axioms PeriodFactor.Numbers.target_of_finite_comparisons
