import PeriodFactor.HodgeLabels
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Galois.Basic

/-!
# Inverse supports on Galois CM fields

Pass from a finite CM field to its normal closure in the algebraic numbers.
Complex conjugation remains uniform across all embeddings. Its centrality on
the normal closure allows inversion of the lifted support, even if the
Galois group is nonabelian.
-/

noncomputable section
namespace PeriodFactor.Numbers.Galois
open NumberField IntermediateField ComplexConjugate

abbrev GalE (E : IntermediateField ℚ k) := E ≃ₐ[ℚ] E

def restriction (E : IntermediateField ℚ k) [IsGalois ℚ E] (γ : Γ) : GalE E :=
  (liftΓ γ).restrictNormal E

def barAut (E : IntermediateField ℚ k) [IsGalois ℚ E] : GalE E :=
  conjK.restrictNormal E

def flip (E : IntermediateField ℚ k) [IsGalois ℚ E] (g : GalE E) : GalE E :=
  barAut E * g

theorem restriction_apply (E : IntermediateField ℚ k) [IsGalois ℚ E] (γ : Γ) (x : E) :
    (restriction E γ x).val = liftΓ γ x.val :=
  (liftΓ γ).restrictNormal_commutes E x

theorem barAut_apply (E : IntermediateField ℚ k) [IsGalois ℚ E] (x : E) :
    (barAut E x).val = bar x.val :=
  conjK.restrictNormal_commutes E x

/-- Conjugation commutes with all embeddings on a subfield. -/
def commuting : IntermediateField ℚ k where
  carrier := {x | ∀ γ : Γ, γ (conjK x) = c γ x}
  mul_mem' := by
    intro x y hx hy γ
    change γ (conjK (x*y)) = c γ (x*y)
    rw [map_mul,map_mul,map_mul,hx γ,hy γ]
  one_mem' := by
    intro γ
    change γ (conjK 1) = c γ 1
    simp only [map_one]
  add_mem' := by
    intro x y hx hy γ
    change γ (conjK (x+y)) = c γ (x+y)
    rw [map_add,map_add,map_add,hx γ,hy γ]
  zero_mem' := by
    intro γ
    change γ (conjK 0) = c γ 0
    simp only [map_zero]
  inv_mem' := by
    intro x hx γ
    change γ (conjK x⁻¹) = c γ x⁻¹
    rw [map_inv₀,map_inv₀,map_inv₀,hx γ]
  algebraMap_mem' := by
    intro r γ
    change γ (conjK (algebraMap ℚ k r)) = c γ (algebraMap ℚ k r)
    rw [conjK.commutes,AlgHom.commutes,AlgHom.commutes]

theorem closure_commutes (K : IntermediateField ℚ k) [NumberField K] [IsCMField K]
    (z : normalClosure ℚ K k) : Commutes z.val := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  have h : normalClosure ℚ K k ≤ commuting := by
    apply normalClosure_le_iff.mpr
    intro φ a ha
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨g,hg⟩ := IsAlgClosed.surjective_restrictDomain_of_isAlgebraic
      (E := k) (L := K) (K := ℚ) (M := k) φ
    have he : g x.val = φ x := DFunLike.congr_fun hg x
    change φ x ∈ commuting
    rw [← he]
    exact (commutes_CM K x).conjugate
      (AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g))
  exact h z.prop

theorem uniform_conj (E : IntermediateField ℚ k) [IsGalois ℚ E]
    (hc : ∀ z : E, Commutes z.val) (φ : Places E) (x : E) :
    φ (barAut E x) = conj (φ x) := by
  obtain ⟨γ,rfl⟩ := restrict_surjective E φ
  change γ (barAut E x).val = conj (γ x.val)
  rw [barAut_apply]
  exact hc x γ

/-- The normal closure of a finite CM field is again a CM field. -/
theorem closure_CM (K : IntermediateField ℚ k) [NumberField K] [IsCMField K] :
    IsCMField (normalClosure ℚ K k) := by
  let E := normalClosure ℚ K k
  haveI : NumberField E := ⟨⟩
  haveI : IsGalois ℚ E := inferInstance
  have h : K ≤ E := fun z hz => K.val.fieldRange_le_normalClosure ⟨⟨z,hz⟩,rfl⟩
  letI : Algebra K E := (IntermediateField.inclusion h).toAlgebra
  haveI : IsTotallyComplex E := NumberField.isTotallyComplex_of_algebra K E
  apply IsCMField.of_forall_isConj E (σ := barAut E)
  intro φ
  apply RingHom.ext
  intro z
  exact (uniform_conj E (closure_commutes K) φ.toRatAlgHom z).symm

theorem barAut_central (E : IntermediateField ℚ k) [NumberField E] [IsCMField E]
    [IsGalois ℚ E] (g : GalE E) : barAut E * g = g * barAut E := by
  apply AlgEquiv.ext
  intro x
  let φ := restrict E inclusion
  apply φ.injective
  change φ (barAut E (g x)) = φ (g (barAut E x))
  rw [uniform_conj E (commutes_CM E)]
  exact (uniform_conj E (commutes_CM E) (φ.comp g.toAlgHom) x).symm

theorem barAut_inv (E : IntermediateField ℚ k) [IsGalois ℚ E] :
    (barAut E)⁻¹ = barAut E := by
  apply inv_eq_iff_mul_eq_one.mpr
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  change (barAut E (barAut E x)).val = x.val
  rw [barAut_apply,barAut_apply]
  exact Subtype.ext (Complex.conj_conj _)

variable {K E : IntermediateField ℚ k} {w : ℕ}

/-- Pull back a support to the larger field, then invert in its Galois group. -/
def invType (h : K ≤ E) (m : Places K → ℕ) (g : GalE E) : ℕ :=
  m (((restrict E inclusion).comp (g⁻¹).toAlgHom).comp (IntermediateField.inclusion h))

theorem inverse_weight [NumberField E] [IsCMField E] [IsGalois ℚ E] (h : K ≤ E)
    (m : Places K → ℕ) (hw : CM.Weight placeConj w m) :
    CM.Weight (flip E) w (invType h m) := by
  intro g
  unfold invType flip
  rw [mul_inv_rev,barAut_inv,← barAut_central]
  have he : (((restrict E inclusion).comp (barAut E * g⁻¹).toAlgHom).comp
      (IntermediateField.inclusion h)) = placeConj
      (((restrict E inclusion).comp (g⁻¹).toAlgHom).comp (IntermediateField.inclusion h)) := by
    apply AlgHom.ext
    intro z
    exact uniform_conj E (commutes_CM E) (restrict E inclusion)
      (g⁻¹ (IntermediateField.inclusion h z))
  rw [he]
  exact hw _

theorem inverse_eval [IsGalois ℚ E] (h : K ≤ E) (m : Places K → ℕ) (γ : Γ) :
    invType h m (restriction E γ)⁻¹ = m (restrict K γ) := by
  unfold invType
  rw [inv_inv]
  apply congrArg m
  apply AlgHom.ext
  intro z
  exact congrArg inclusion (restriction_apply E γ (IntermediateField.inclusion h z))

/-- Lift to a Galois CM field, with the same weight and inverse support. -/
theorem inverse_lift (K : IntermediateField ℚ k) [NumberField K] [IsCMField K]
    (m : Places K → ℕ) (hm : CM.Weight placeConj w m) :
    ∃ E : IntermediateField ℚ k, K ≤ E ∧ NumberField E ∧ IsCMField E ∧
      ∃ _ : IsGalois ℚ E, ∃ n : GalE E → ℕ, CM.Weight (flip E) w n ∧
        ∀ γ, n ((restriction E γ)⁻¹) = m (restrict K γ) := by
  let E := normalClosure ℚ K k
  haveI : NumberField E := ⟨⟩
  haveI : IsCMField E := closure_CM K
  haveI : IsGalois ℚ E := inferInstance
  have h : K ≤ E := fun z hz => K.val.fieldRange_le_normalClosure ⟨⟨z,hz⟩,rfl⟩
  exact ⟨E,h,inferInstance,inferInstance,inferInstance,invType h m,
    inverse_weight h m hm,inverse_eval h m⟩

variable {I : Type}

/-- Realization only for inverse supports on finite Galois CM fields. -/
def InverseTypes (H : I → HPath) (label : I → Γ) : Prop :=
  ∀ E : IntermediateField ℚ k, ∀ [NumberField E] [IsCMField E] [IsGalois ℚ E],
    ∀ m : GalE E → ℕ, CM.Weight (flip E) 1 m →
      ∃ a : P, a ≠ 0 ∧ HodgeWords.Eigen H a (fun i => m ((restriction E (label i))⁻¹))

/-- Supplies the entire `types` field in `HodgeData`. -/
theorem InverseTypes.types {H : I → HPath} {label : I → Γ} (h : InverseTypes H label) :
    ∀ K : IntermediateField ℚ k, NumberField K → IsCMField K →
    ∀ m : Places K → ℕ, CM.Weight placeConj 1 m →
      ∃ a : P, a ≠ 0 ∧ HodgeWords.Eigen H a (fun i => m (restrict K (label i))) := by
  intro K hK hcm m hm
  obtain ⟨E,_,hE,hcmE,hG,n,hn,he⟩ := inverse_lift K m hm
  obtain ⟨a,ha,ea⟩ := h E n hn
  refine ⟨a,ha,fun i => ?_⟩
  simpa only [he] using ea i

end PeriodFactor.Numbers.Galois

