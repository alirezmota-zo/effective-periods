import Presentations

/-! # Polynomial presentations with the coefficient inclusions specified

For each algebra the variables in the numerical factorization law are
the variables in the ambient evaluation isomorphism. The two algebras
share one CM system. The coefficient subalgebras may differ.
-/

noncomputable section
namespace NumericalBridge.ExactPresentation
open PeriodFactor PeriodFactor.Numbers MvPolynomial Simultaneous
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000

/-- The ambient isomorphism evaluates the variables and fixes every coefficient. -/
def Evaluation {σ : Type} (y : σ → P) : Prop :=
  ∃ R : Subalgebra k P, tau ∈ R ∧
    ∃ E : MvPolynomial σ R ≃ₐ[k] P,
      (∀ r : R, E (C r) = (r : P)) ∧ (∀ i, E (X i) = y i)

theorem evaluation {B : Subalgebra k ℂ} {σ : Type} (Q : Coordinates B σ) :
    Evaluation Q.y :=
  ⟨Q.T.coeffs Q.fixed, Q.T.mem_base_of_fixed Q.fixed_tau,
    Q.T.algSplit Q.fixed, Q.T.decode_C, Q.T.algSplit_X Q.fixed⟩

/-- The named values lie among the chosen variables in each presentation. -/
def Joint : Prop :=
  ∃ S : CM.System tau Galois.Γ, S.c = Galois.c ∧ S.ok = Galois.ok ∧
    ∀ big : Bool, ∃ (σ : Type) (y : σ → P) (e : Index ↪ σ),
      y ∘ e = value ∧ NumericalLaw (baseAlg big) S y ∧ Evaluation y

theorem Joint.forget (h : Joint) : JointLaw := by
  obtain ⟨S,hc,ho,H⟩ := h
  refine ⟨S,hc,ho,fun big => ?_⟩
  obtain ⟨σ,y,e,he,law,_⟩ := H big
  exact ⟨σ,y,e,he,law⟩

/-- Retain the evaluation witness when constructing both numerical laws. -/
theorem both (h : HasFiniteSource) : Joint := by
  obtain ⟨p,H⟩ := h
  have L : LogsIndependent := H.primeLogs
  have Z (n : ℕ) : (oddValue n:ℂ) ∉ earlier (2*n+2) := by
    obtain ⟨D⟩ := H.oddFrame n
    exact OddTest.outside H.selected n D (FiniteSource.oddRaw n)
  obtain ⟨I,A,⟨N⟩⟩ := comparisons_of_finite_source ⟨p,H⟩
  obtain ⟨T,_,⟨W⟩,M,R⟩ := N.resolves
  have h8 := ((M.probes true).responds_iff
    (Submodule.subset_span (raw_sub false _ raw_zeta35))).mp R.double
  have hs := seeds_indep L Z h8
  refine ⟨W.system,rfl,rfl,?_⟩
  intro big
  have hb : ∀ s, seeds s ⊆ raw big s := by
    cases big
    · exact sub_small
    · exact seeds_sub FiniteSource.oddRaw
  have hi : ∀ s, LinearIndepOn k (weightProjection {(tau:ℂ)} (raw big) s) (seeds s) := by
    cases big
    · exact fun s => independent_small s (hs s)
    · exact hs
  obtain ⟨D,hD⟩ := Selection.with_seeds seeds hb hi
  obtain ⟨Q,hQ⟩ := (M.probes big).coordinates D
  obtain ⟨e,he⟩ := embedBoth L hD
  refine ⟨D.Ix,Q.y,e,by rw [hQ,he],?_,evaluation Q⟩
  exact system_law W.system W.units ((T N.base).scales (M.probes big).grade) Q

theorem paper (h : HasFiniteSource) : Paper ∧ Joint := by
  have J := both h
  exact ⟨⟨target_of_finite_source h, simultaneous_of_finite_source h, J.forget,
    bounded_of_finite_source h, simultaneous_prime_ideals h⟩, J⟩

end NumericalBridge.ExactPresentation

#check NumericalBridge.ExactPresentation.both
#check NumericalBridge.ExactPresentation.paper
#print axioms NumericalBridge.ExactPresentation.both
#print axioms NumericalBridge.ExactPresentation.paper
