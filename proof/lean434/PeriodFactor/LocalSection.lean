import PeriodFactor.Ideal

/-!
# Prime ideal transfer from sections on finite sets

Every witness to membership in an extended ideal involves only finitely
many coefficients. A section defined on a subalgebra containing those
coefficients and the elements being tested suffices. There is no need for
different sections to agree, or for the subalgebra to be finitely generated.
-/

noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial

def Sections (k : Type*) [Field k] {A σ : Type*} [CommRing A] [Algebra k A]
    (y : σ → A) : Prop :=
  ∀ s : Finset A, ∃ (R : Subalgebra k A) (hy : ∀ i, y i ∈ R)
    (F : R →ₐ[k] MvPolynomial σ A),
    (∀ a ∈ s, a ∈ R) ∧ (∀ i, F ⟨y i,hy i⟩ = X i) ∧ (∀ a, eval y (F a) = (a : A))

namespace Sections
variable {k A σ : Type*} [Field k] [CommRing A] [Algebra k A] {y : σ → A}

theorem restrict_eval (R : Subalgebra k A) (hy : ∀ i, y i ∈ R) (p : MvPolynomial σ k) :
    (aeval (fun i => (⟨y i,hy i⟩ : R)) p : A) = aeval y p := by
  change R.val (aeval (fun i => (⟨y i,hy i⟩ : R)) p) = _
  rw [comp_aeval_apply]
  rfl

theorem send_eval (R : Subalgebra k A) (hy : ∀ i, y i ∈ R)
    (F : R →ₐ[k] MvPolynomial σ A) (hF : ∀ i, F ⟨y i,hy i⟩ = X i)
    (p : MvPolynomial σ k) :
    F (aeval (fun i => (⟨y i,hy i⟩ : R)) p) = MvPolynomial.map (algebraMap k A) p := by
  rw [comp_aeval_apply]
  simp only [hF]
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, MvPolynomial.algebraMap_apply, map_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,hp,aeval_X,map_X]

/-- Any section defined on a sufficiently large finite set of coefficients
sends the ideal membership witness into the ideal after extension of scalars. -/
theorem finite_lift (I : Ideal (MvPolynomial σ k)) {a : A}
    (ha : a ∈ I.map (aeval y).toRingHom) :
    ∃ s : Finset A, ∀ (R : Subalgebra k A) (hy : ∀ i, y i ∈ R)
      (F : R →ₐ[k] MvPolynomial σ A), (∀ c ∈ s, c ∈ R) →
        (∀ i, F ⟨y i,hy i⟩ = X i) →
        ∃ z : R, (z : A) = a ∧ F z ∈ I.map (MvPolynomial.map (algebraMap k A)) := by
  classical
  unfold Ideal.map Ideal.span at ha
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨p,hp,rfl⟩ := hx
    refine ⟨∅,fun R hy F _ hF =>
      ⟨aeval (fun i => (⟨y i,hy i⟩ : R)) p,restrict_eval R hy p,?_⟩⟩
    rw [send_eval R hy F hF]
    exact Ideal.mem_map_of_mem _ hp
  | zero =>
    exact ⟨∅,fun _ _ F _ _ => ⟨0,rfl,by rw [map_zero]; exact Ideal.zero_mem _⟩⟩
  | add a b _ _ ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    refine ⟨s ∪ t, fun R hy F hR hF => ?_⟩
    obtain ⟨x,hx,hx'⟩ := hs R hy F (fun c hc => hR c (Finset.mem_union_left _ hc)) hF
    obtain ⟨z,hz,hz'⟩ := ht R hy F (fun c hc => hR c (Finset.mem_union_right _ hc)) hF
    refine ⟨x+z,?_,?_⟩
    · exact congrArg₂ (· + ·) hx hz
    · rw [map_add]
      exact Ideal.add_mem _ hx' hz'
  | smul c a _ ha =>
    obtain ⟨s,hs⟩ := ha
    refine ⟨insert c s,fun R hy F hR hF => ?_⟩
    obtain ⟨x,hx,hx'⟩ := hs R hy F (fun z hz => hR z (Finset.mem_insert_of_mem hz)) hF
    refine ⟨(⟨c,hR c (Finset.mem_insert_self _ _)⟩ : R) * x,?_,?_⟩
    · exact congrArg (c * ·) hx
    · rw [map_mul]
      exact Ideal.mul_mem_left _ _ hx'

theorem specialize (I : Ideal (MvPolynomial σ k)) {p : MvPolynomial σ A}
    (hp : p ∈ I.map (MvPolynomial.map (algebraMap k A))) (y : σ → A) :
    eval y p ∈ I.map (aeval y).toRingHom := by
  have he : (eval y).comp (MvPolynomial.map (algebraMap k A)) =
      (aeval y : MvPolynomial σ k →ₐ[k] A).toRingHom :=
    RingHom.ext fun q => eval_map _ _ q
  have h := Ideal.mem_map_of_mem (eval y) hp
  rwa [Ideal.map_map,he] at h

variable [Nontrivial A]

theorem contract (H : Sections k y) (I : Ideal (MvPolynomial σ k)) :
    (I.map (aeval y).toRingHom).comap (aeval y).toRingHom = I := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp le_rfl)
  intro p hp
  obtain ⟨s,hs⟩ := finite_lift (y := y) I (a := aeval y p) hp
  obtain ⟨R,hy,F,hR,hF,_⟩ := H s
  obtain ⟨z,hz,hz'⟩ := hs R hy F hR hF
  have he : z = aeval (fun i => (⟨y i,hy i⟩ : R)) p :=
    Subtype.ext (hz.trans (restrict_eval R hy p).symm)
  rw [he,send_eval R hy F hF] at hz'
  have hm : p ∈ (I.map (MvPolynomial.map (algebraMap k A))).comap
    (MvPolynomial.map (algebraMap k A)) := hz'
  rwa [contract_baseChange] at hm

theorem injective (H : Sections k y) :
    Function.Injective (aeval y : MvPolynomial σ k →ₐ[k] A) := by
  intro p q h
  apply sub_eq_zero.mp
  have he := H.contract (⊥ : Ideal (MvPolynomial σ k))
  have hm : p - q ∈ ((⊥ : Ideal (MvPolynomial σ k)).map (aeval y).toRingHom).comap
      (aeval y).toRingHom := by
    change aeval y (p - q) ∈ (⊥ : Ideal (MvPolynomial σ k)).map (aeval y).toRingHom
    rw [map_sub,h,sub_self]
    exact Ideal.zero_mem _
  rw [he] at hm
  exact hm

variable [IsAlgClosed k] [IsDomain A]

omit [Nontrivial A] in
theorem prime (H : Sections k y) (I : Ideal (MvPolynomial σ k)) [hI : I.IsPrime] :
    (I.map (aeval y).toRingHom).IsPrime := by
  classical
  refine Ideal.isPrime_iff.mpr ⟨?_,?_⟩
  · intro he
    apply hI.ne_top
    rw [← H.contract I,he]
    rfl
  · intro a b hab
    obtain ⟨s,hs⟩ := finite_lift (y := y) I hab
    obtain ⟨R,hy,F,hR,hF,hback⟩ := H (insert a (insert b s))
    obtain ⟨z,hz,hz'⟩ := hs R hy F
      (fun c hc => hR c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc))) hF
    let u : R := ⟨a,hR a (by simp)⟩
    let v : R := ⟨b,hR b (by simp)⟩
    have he : z = u * v := Subtype.ext hz
    rw [he,map_mul] at hz'
    have hprime := prime_baseChange (R := A) I
    rcases hprime.mem_or_mem hz' with hu | hv
    · left
      have h := specialize I hu y
      rw [hback] at h
      exact h
    · right
      have h := specialize I hv y
      rw [hback] at h
      exact h

omit [Nontrivial A] in
theorem survives (H : Sections k y) {p : MvPolynomial σ k} (hp : Prime p) :
    Prime (aeval y p) := by
  have hn := (map_ne_zero_iff _ H.injective).mpr hp.ne_zero
  apply (Ideal.span_singleton_prime hn).mp
  haveI : (Ideal.span ({p} : Set (MvPolynomial σ k))).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have h := H.prime (Ideal.span ({p} : Set (MvPolynomial σ k)))
  rwa [Ideal.map_span,Set.image_singleton] at h

end Sections
end PeriodFactor.FiniteMotion
