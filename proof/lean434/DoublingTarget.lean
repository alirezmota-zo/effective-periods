import DyadicWeights
import MixedRows
import NamedReflection
import CMUnitTest

/-! # One simultaneous reduction for the original numerical target -/

noncomputable section
namespace PeriodFactor.Numbers
open Moving Polynomial CMPairs
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

variable {I : Type}

structure DoublingData (F : I → P →ₐ[k] P) (base : I) where
  tate : ∀ i, F i tau = 2*tau
  rows : IntegralRows F
  mixed : MixedRows F base
  named : ReflectionRows F base
  orbit : DyadicOrbit F

namespace DoublingData
variable {F : I → P →ₐ[k] P} {base : I}

/-- The same recovered gradings work for the divisor and mixed tests. -/
theorem resolves (D : DoublingData F base) :
    ∃ T : I → Grading k P, (∀ i a, ((T i).H a).eval 2 = F i a) ∧
      Nonempty TateWeights ∧ MatrixPaths (T base) (fun i => (T i).H) ∧
      ThreeResponses (T base) (fun i => (T i).H) := by
  obtain ⟨T,hf,hb⟩ := D.rows.lift
  exact ⟨T,hf,D.orbit.nonempty T hf D.tate,D.mixed.paths T hf D.tate hb,
    D.named.responses T hf⟩

theorem units (D : DoublingData F base) : ∃ μ : Kind → P, UnitTest μ := by
  obtain ⟨_,_,W,_⟩ := D.resolves
  exact unitTest_iff.mpr W

theorem target (D : DoublingData F base) : Target := by
  obtain ⟨_,_,⟨W⟩,M,H⟩ := D.resolves
  exact target_of_matrices W M H

end DoublingData

/-- For each finite subset of the generators a separate local homomorphism
suffices. The row and orbit tests are made on the unique extension. -/
theorem target_of_local_substitutions {S : Set P} (hg : Algebra.adjoin k S = ⊤)
    (base : I) (y : I → S → P)
    (h : ∀ (i : I) (s : Finset S), ∃ (D : Subalgebra k P) (mem : ∀ j : ↥s, j.val.val ∈ D)
      (f : D →ₐ[k] P), ∀ j : ↥s, f ⟨j.val.val, mem j⟩ = y i j.val)
    (tests : ∀ F : I → P →ₐ[k] P, (∀ i (j : S), F i j.val = y i j) →
      Nonempty (DoublingData F base)) : Target := by
  have t (i : I) := RelationMap.existsUnique hg (RelationMap.of_witnesses (h i))
  choose F hf using fun i => (t i).exists
  exact (tests F hf).some.target

end PeriodFactor.Numbers
#check PeriodFactor.Numbers.DoublingData.resolves
#check PeriodFactor.Numbers.target_of_local_substitutions
#print axioms PeriodFactor.Numbers.DoublingData.target
#print axioms PeriodFactor.Numbers.target_of_local_substitutions
