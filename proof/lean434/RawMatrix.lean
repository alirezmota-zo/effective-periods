import RawTarget
import TangentFinite
import MatrixDetection
import GradeScalar

/-! # Sufficient matrix tests for the original target

The response test is finite at each weight. No basis of the quotient by
earlier generators is part of the hypotheses.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Moving Polynomial
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

def integralInputs : Set P := {a | (a:ℂ) ∈ generators}

theorem integral_adjoin : Algebra.adjoin k integralInputs = ⊤ := by
  apply top_unique
  intro a _
  let S := Algebra.adjoin k integralInputs
  have ge : P ≤ S.map P.val := by
    apply Algebra.adjoin_le
    intro x hx
    let b : P := ⟨x,Algebra.subset_adjoin hx⟩
    exact ⟨b,Algebra.subset_adjoin (show b ∈ integralInputs from hx),rfl⟩
  obtain ⟨b,hb,e⟩ := ge a.property
  exact (show b = a from Subtype.ext e) ▸ hb

variable {I : Type} {G : Grading k P} {T : I → P →ₐ[k] Polynomial P}

structure MatrixPaths (G : Grading k P) (T : I → P →ₐ[k] Polynomial P) : Prop where
  grade : G.H tau = monomial 1 tau
  one : ∀ i a, (T i a).eval 1 = a
  tate : ∀ i, T i tau = monomial 1 tau
  bounded : ∀ a ∈ integralInputs, ∃ V : Submodule k P, FiniteDimensional k V ∧
    ∀ i, Grading.tangent (T i) a ∈ V
  homogeneous : ∀ n (a:P), (a:ℂ) ∈ raw true n → G.H a = monomial (n+1) a
  stable : ∀ big n (a:P), (a:ℂ) ∈ raw big n → ∀ s i,
    ((G.part (s+1) (Grading.tangent (T i)) a : P):ℂ) ∈ baseAlg big
  matrices : ∀ big, MatrixDetection big G T

theorem raw_sub (big : Bool) (s : ℕ) : raw big s ⊆ raw true s := by
  rintro z (h | h | ⟨_,h⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨rfl,h⟩)

theorem MatrixPaths.probes (M : MatrixPaths G T) (big : Bool) : RawProbes big G T := by
  have hom (n) (a:P) (ha : (a:ℂ) ∈ raw big n) : G.H a = monomial (n+1) a :=
    M.homogeneous n a (raw_sub big n ha)
  refine ⟨M.grade,M.one,M.tate,
    G.finite_response_of_generators T M.one integral_adjoin M.bounded,?_,
    M.stable big,?_, (M.matrices big).detect⟩
  · intro n a ha
    rw [hom n a ha]
    exact natDegree_monomial_le _
  · intro s a ha i
    exact grade_scalar G big M.grade hom s a ha (T i) (M.stable big s a ha s i)

theorem target_of_matrices (W : TateWeights) (M : MatrixPaths G T)
    (H : ThreeResponses G T) : Target :=
  target_of_raw_probes W (M.probes false) (M.probes true) H

end PeriodFactor.Numbers
#check PeriodFactor.Numbers.target_of_matrices
#print axioms PeriodFactor.Numbers.target_of_matrices
