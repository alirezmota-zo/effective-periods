import PeriodFactor.GradedPart
import PeriodFactor.ScaleOrbit
import PeriodFactor.Numbers

/-! # Weighted doubling from a grading

The finite tuple consists of the homogeneous pieces appearing in the given
finite set, together with one marked element of degree one. Evaluation of
the grading at two sends polynomial relations to the required relations.
-/

namespace PeriodFactor

theorem Moving.Grading.scales {K : Type*} {A : Type} [Field K] [CommRing A] [Algebra K A]
    (G : Moving.Grading K A) {t : A} (ht : G.H t = Polynomial.monomial 1 t) :
    FiniteMotion.Scales K t := by
  classical
  intro s
  let I := Σ a : ↥s, ↥(G.H (a : A)).support
  let b : Option I → A := fun u => u.elim t (fun j => (G.H j.1.val).coeff j.2.val)
  let w : Option I → ℕ := fun u => u.elim 1 (fun j => j.2.val)
  have eq (j : Option I) : G.H (b j) = Polynomial.monomial (w j) (b j) := by
    cases j with
    | none => exact ht
    | some j => exact G.graded j.1.val j.2.val
  refine ⟨Option I, inferInstance, b, w, none, ?_, rfl, rfl, ?_⟩
  · intro a ha
    have em : ∑ i ∈ (G.H a).support, (G.H a).coeff i ∈ Algebra.adjoin K (Set.range b) := by
      apply Subalgebra.sum_mem
      intro i hi
      exact Algebra.subset_adjoin ⟨some ⟨⟨a, ha⟩, i, hi⟩, rfl⟩
    rwa [G.decompose] at em
  · intro p hp
    let f : A →ₐ[K] A :=
      ((Polynomial.aeval (2 : A) : Polynomial A →ₐ[A] A).restrictScalars K).comp G.H
    have hf (j : Option I) : f (b j) = b j * (2 : A) ^ w j := by
      change Polynomial.aeval (2 : A) (G.H (b j)) = _
      rw [eq, Polynomial.aeval_monomial, Algebra.algebraMap_self_apply]
    have e := congrArg f hp
    rw [MvPolynomial.comp_aeval_apply, map_zero] at e
    simpa only [hf] using e

namespace Numbers

theorem scales_of_grading (G : Moving.Grading k P)
    (ht : G.H tau = Polynomial.monomial 1 tau) : FiniteMotion.Scales k tau :=
  G.scales ht

end Numbers
end PeriodFactor
