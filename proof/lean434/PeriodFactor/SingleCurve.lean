import PeriodFactor.NumericalMotion

/-!
# Prime transfer from a single polynomial curve

After localization the normalized chart restricts to scalar extension
on the coordinate ring. This proves independence and allows flat
saturation. At the zero fibre only a factorization into two nonunits is
needed. The curve does not have to satisfy a group law.
-/

noncomputable section
namespace PeriodFactor
open MvPolynomial
namespace Curve.LocalCurve
open LocalizedContraction

variable {k A Ω σ Γ : Type*} [Field k] [CommRing A] [Algebra k A]
    [CommRing Ω] [Algebra k Ω] {τ : A} {y : σ → A}

/-- Extend coefficients along the canonical map to the localized ring. -/
def ofPolynomial (H : A →ₐ[k] Polynomial A) (h1 : ∀ a, (H a).eval 1 = a)
    (ht : H τ = Polynomial.C τ * Polynomial.X) : LocalCurve k Ω τ where
  H := (Polynomial.mapAlgHom (j k Ω τ)).comp H
  at_one := by
    intro a
    let f := (j k Ω τ).toRingHom
    change ((H a).map f).eval 1 = f a
    rw [← map_one f,Polynomial.eval_map_apply,h1]
  tate := by
    change (H τ).map (j k Ω τ).toRingHom = _
    rw [ht,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]
    rfl

variable [IsDomain A] [IsDomain Ω] [IsAlgClosed k] (M : LocalCurve k Ω τ)
    (h0 : τ ≠ 0) (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ)

include M h0 hs ht

theorem independent : Function.Injective (present k τ y) := by
  letI : IsDomain (Localization.Away τ) := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  letI : IsDomain (Over k Ω τ) := IdealTransfer.tensor_domain
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv'.mp (unit_image k Ω τ)
  intro p q hpq
  have e := congrArg (chart T M.H v hs) hpq
  rw [chart_base T hs ht _ _ v hv M.tate,chart_base T hs ht _ _ v hv M.tate] at e
  exact Algebra.TensorProduct.includeRight_injective (B := Poly σ k)
    (algebraMap k (Over k Ω τ)).injective e

/-- The criterion for extension of prime ideals uses no divisor labels. -/
theorem transfer {x z : A} (he : τ = x*z) (hx : ¬ IsUnit x) (hz : ¬ IsUnit z)
    (J : Ideal (Poly σ k)) (hJ : J.IsPrime) :
    (J.map (present k τ y).toRingHom).IsPrime ↔ X none ∉ J := by
  constructor
  · exact fun hp h => zero_of_split T hs ht h0 he hx hz J hJ.ne_top h hp
  · exact fun h => prime_of_saturated h0 T hs ht M J hJ
      (saturated T hs ht (M.independent h0 T hs ht) J hJ h)

theorem extension [Nonempty Γ] (S : CM.System τ Γ) : ExtensionLaw k S y := by
  obtain ⟨x,z,he,hx,hz⟩ := S.split_tate
  have hi := M.independent h0 T hs ht
  have tr := M.transfer h0 T hs ht he hx.not_isUnit hz.not_isUnit
  have surv (p : Poly σ k) (hp : Prime p) (hn : ¬ Associated p (X none)) :
      Prime (present k τ y p) := by
    apply (Ideal.span_singleton_prime ((map_ne_zero_iff _ hi).mpr hp.ne_zero)).mp
    have hJ := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    have h := (tr _ hJ).mpr fun h => hn (hp.irreducible.associated_of_dvd
      X_prime.irreducible (Ideal.mem_span_singleton.mp h))
    rw [Ideal.map_span,Set.image_singleton] at h
    exact h
  refine ⟨⟨T.coeffs hs,T.mem_base_of_fixed ht,T.algSplit hs,T.algSplit_X hs⟩,hi,tr,
    fun p hp => surv p (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp),?_⟩
  intro f hf
  obtain ⟨u,m,ps,hu,he,hps⟩ := decompose_mvPolynomial (X none) hf
  have hu' := (isUnit_iff_ne_zero.mpr hu).map (C : k →+* Poly σ k)
  have he' : Associated f (X none ^ m * ps.prod) := by
    rw [he,mul_assoc]
    exact associated_unit_mul_left _ _ hu'
  refine ⟨u,m,ps,hu,he,hps,extracted_exponent X_prime.irreducible he' hps,
    S.factorLaw ?_ ?_⟩
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact surv p (hps p hp).1 (hps p hp).2
  · simpa only [map_mul,map_pow,present_none,map_list_prod] using he'.map (present k τ y)

end Curve.LocalCurve

namespace Numbers
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
variable {Ω : Type*} [CommRing Ω] [IsDomain Ω] [Algebra k Ω]

theorem law_of_local_curve {σ : Type} {B : Subalgebra k ℂ} (F : TateWeights)
    (M : Curve.LocalCurve k Ω tau) (Q : Coordinates B σ) : NumericalLaw B F.system Q.y := by
  have H := M.extension tau_ne_zero Q.T Q.fixed Q.fixed_tau F.system
  let φ := present k tau Q.y
  have hi : Function.Injective (P.val.comp φ) := fun _ _ h => H.independent (Subtype.ext h)
  refine ⟨?_,?_,H,F.units,CM.System.Discrete.classify F.system F.units,?_⟩
  · rw [← Q.image_eq]
    rintro _ ⟨p,rfl⟩
    exact (φ p).property
  · have aux : ∀ (T : Subalgebra k ℂ), (P.val.comp φ).range = T →
        ∃ e : Poly σ k ≃ₐ[k] T, ∀ p, (e p : ℂ) = (φ p : ℂ) := by
      rintro _ rfl
      exact ⟨AlgEquiv.ofInjective _ hi,fun _ => rfl⟩
    exact aux B Q.image_eq
  · intro a ha hn
    rw [← Q.image_eq] at ha
    obtain ⟨f,hf⟩ := ha
    have he : φ f = a := Subtype.ext hf
    have hne : f ≠ 0 := by
      intro h
      apply hn
      rw [← he,h,map_zero]
    obtain ⟨_,m,ps,_,_,_,_,h⟩ := H.law f hne
    rw [← he]
    exact ⟨m,ps.map φ,h⟩

theorem target_of_local_curve (F : TateWeights) (Q : MixedCoordinates)
    (M : Curve.LocalCurve k Ω tau) : Target := by
  obtain ⟨σ,ρ,⟨U,hn⟩,⟨V⟩⟩ := Q
  have h := law_of_local_curve F M U
  have hp : ∀ a ∈ Set.range U.y, Prime a := by
    rintro _ ⟨i,rfl⟩
    exact h.extension.coord_prime i
  have pairs : F.system.TwoPairs := Galois.twoPairs
  refine ⟨σ,ρ,F.system,U.y,V.y,rfl,rfl,h,law_of_local_curve F M V,
    fun _ _ hd => F.system.not_prime hd pairs,?_,hp _ hn.1,hp _ hn.2.1,hp _ hn.2.2,
    twentyTwo_of_degree F.system.toDegree F.system.split_tate (hp _ hn.1)⟩
  intro a ha hunit hne
  obtain ⟨n,hn,hw,h⟩ := F.system.proper_iff.mp ⟨ha,hunit,hne⟩
  have hd : a ∣ tau^1 := by simpa using ha
  refine ⟨(F.system.irr_type_iff hd).mpr ⟨n,hn,hw,h⟩,
    F.system.not_prime hd pairs,n,⟨hn,hw,h⟩,?_⟩
  rintro m ⟨hm,hmw,hma⟩
  exact F.system.inj hm hmw hn hw (hma.symm.trans h)

theorem target_of_curve (F : TateWeights) (Q : MixedCoordinates)
    (H : P →ₐ[k] Polynomial P) (h1 : ∀ a, (H a).eval 1 = a)
    (ht : H tau = Polynomial.C tau * Polynomial.X) : Target :=
  target_of_local_curve (Ω := k) F Q (Curve.LocalCurve.ofPolynomial H h1 ht)

end Numbers
end PeriodFactor
