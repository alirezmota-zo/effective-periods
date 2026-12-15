import BlockSpectrum
import MixedOrbit
import NamedOrbit
import DoublingTarget

/-! # The numerical theorem from a directed family of geometric comparisons

The endomorphisms and polynomial gradings are constructed internally.
There is no supplied unit classification, no assumed prime, and no
assumption about tangent values. Realizing the specified comparisons for
the numerical ring is a separate existence problem.
-/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion Galois Moving Polynomial
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000

variable {I : Type}

structure GeometricBlocks (A : Blocks I) where
  dir : Γ → I
  label : I → Γ
  section_dir : ∀ γ, label (dir γ) = γ
  base : I
  geometry : ∀ j, BlockGeometry (A.R j) dir label
  tate : ∃ j, ∃ e : (A.R j).Index, flat (A.R j).B e = tau ∧
    ∀ i, flat ((A.R j).out i) e = 2*tau
  cm : CMLeft A.F label
  mixed : MixedOrbit A.F base
  named : NamedOrbit A.F base

namespace GeometricBlocks
variable {A : Blocks I} (D : GeometricBlocks A)

include D in
theorem doubles (i : I) : A.F i tau = 2*tau := by
  obtain ⟨j,e,h,ht⟩ := D.tate
  exact (congrArg (A.F i) h).symm.trans ((A.entry i j e).trans (ht i))

theorem resolves (D : GeometricBlocks A) :
    ∃ T : I → Grading k P, (∀ i a, ((T i).H a).eval 2 = A.F i a) ∧
      Nonempty TateWeights ∧ MatrixPaths (T D.base) (fun i => (T i).H) ∧
      ThreeResponses (T D.base) (fun i => (T i).H) := by
  obtain ⟨T,hf,hb⟩ := A.rows.lift
  have E := A.polarized D.section_dir D.geometry D.cm
  exact ⟨T,hf,E.nonempty T hf D.doubles,D.mixed.rows.paths T hf D.doubles hb,
    D.named.responses T hf⟩

include D in
theorem target : Target := by
  obtain ⟨_,_,⟨W⟩,M,H⟩ := D.resolves
  exact target_of_matrices W M H

include D in
theorem units : ∃ μ : CMPairs.Kind → P, CMPairs.UnitTest μ :=
  CMPairs.target_unit_test D.target

end GeometricBlocks

/-- This proposition contains the outstanding numerical existence claim. -/
def GeometricExistence : Prop :=
  ∃ (I : Type) (A : Blocks I), Nonempty (GeometricBlocks A)

theorem target_of_geometric_existence : GeometricExistence → Target := by
  rintro ⟨_,_,⟨D⟩⟩
  exact D.target

end PeriodFactor.Numbers
#check PeriodFactor.Numbers.GeometricBlocks.resolves
#check PeriodFactor.Numbers.target_of_geometric_existence
#print axioms PeriodFactor.Numbers.GeometricBlocks.units
#print axioms PeriodFactor.Numbers.target_of_geometric_existence
