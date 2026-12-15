import PeriodFactor.Away
import PeriodFactor.Saturation

/-!
# Prime ideals and all divisors without the projection assumption

Only the coefficient ring of the single auxiliary curve is localized.
The conclusion and the transport are statements in the original ring.
-/
noncomputable section
namespace PeriodFactor
namespace CM.Paths
open MvPolynomial
variable {A k Ω σ Γ D I : Type*} [CommRing A] [IsDomain A] [Field k] [Algebra k A]
    [CommRing D] [IsDomain D] [CharZero D] {τ : A} [Nonempty Γ] {y : σ → A}
    [CommRing Ω] [IsDomain Ω] [Algebra k Ω] [IsAlgClosed k]
    (F : Paths k D I Γ τ) (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) (M : Curve.LocalCurve k Ω τ)

include F M hs ht

/-- The fibre over zero is detected before localization. All other
prime ideals descend by flatness over the polynomial line. -/
theorem transfer (J : Ideal (Poly σ k)) (hJ : J.IsPrime) :
    (J.map (present k τ y).toRingHom).IsPrime ↔ X none ∉ J := by
  constructor
  · exact fun hp h => F.zero_fibre T hs ht J hJ h hp
  · intro h
    exact Curve.prime_of_saturated F.nz_tau T hs ht M J hJ
      (saturated T hs ht (F.injective_present T hs ht) J hJ h)

theorem survives {p : Poly σ k} (hp : Prime p) (hpt : ¬ Associated p (X none)) :
    Prime (present k τ y p) := by
  have hne := (map_ne_zero_iff _ (F.injective_present T hs ht)).mpr hp.ne_zero
  apply (Ideal.span_singleton_prime hne).mp
  have hJ := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have havoid : X none ∉ Ideal.span ({p} : Set (Poly σ k)) :=
    fun h => hpt (hp.irreducible.associated_of_dvd X_prime.irreducible
      (Ideal.mem_span_singleton.mp h))
  have h := (F.transfer T hs ht M _ hJ).mpr havoid
  rw [Ideal.map_span, Set.image_singleton] at h
  exact h

theorem extension : ExtensionLaw k F.system y := by
  refine ⟨⟨T.coeffs hs, T.mem_base_of_fixed ht, T.algSplit hs, T.algSplit_X hs⟩,
    F.injective_present T hs ht, F.transfer T hs ht M, ?_, ?_⟩
  · intro p hp hn
    exact F.survives T hs ht M (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp) hn
  · intro f hf
    obtain ⟨u,m,ps,hu,he,hps⟩ := decompose_mvPolynomial (X none) hf
    have hu' := (isUnit_iff_ne_zero.mpr hu).map (C : k →+* Poly σ k)
    have he' : Associated f (X none ^ m * ps.prod) := by
      rw [he, mul_assoc]
      exact associated_unit_mul_left _ _ hu'
    refine ⟨u,m,ps,hu,he,hps,extracted_exponent X_prime.irreducible he' hps,
      F.system.factorLaw ?_ ?_⟩
    · intro r hr
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      exact F.survives T hs ht M (hps p hp).1 (hps p hp).2
    · simpa only [map_mul,map_pow,present_none,map_list_prod] using he'.map (present k τ y)

end CM.Paths

namespace Numbers
open Galois (Γ)
open MvPolynomial
variable {σ σ' I D Ω : Type} [CommRing D] [IsDomain D] [CharZero D]
    [CommRing Ω] [IsDomain Ω] [Algebra k Ω] {B : Subalgebra k ℂ}
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ

theorem localized_law (F : CM.Paths k D I Γ tau) (M : Curve.LocalCurve k Ω tau)
    (Q : Coordinates B σ) : NumericalLaw B F.system Q.y := by
  have H := F.extension Q.T Q.fixed Q.fixed_tau M
  let φ := present k tau Q.y
  have hi : Function.Injective (P.val.comp φ) := fun _ _ h => H.independent (Subtype.ext h)
  refine ⟨?_,?_,H,fun _ => F.units_iff,fun _ _ => F.classify,?_⟩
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


/-- A single curve with coefficients in Ω ⊗ P[1/τ] replaces all
requirements for an adapted basis or a projection to P. -/
theorem target_of_localized (F : CM.Paths k D I Γ tau)
    (hc : F.c = Galois.c) (ho : F.ok = Galois.ok)
    (M : Curve.LocalCurve k Ω tau)
    (Q : Coordinates zetaLog σ) (hn : Named Q.y) (Q' : Coordinates iterated σ') :
    Target := by
  have hp : ∀ a ∈ Set.range Q.y, Prime a := by
    rintro _ ⟨i,rfl⟩
    exact Q.T.prime_coord i
  have pairs : F.system.TwoPairs := by
    change ∃ u v, F.ok u ∧ CM.Weight F.c 1 u ∧ F.ok v ∧
      CM.Weight F.c 1 v ∧ u ≠ v ∧ u ≠ (fun x => 1 - v x)
    rw [ho,hc]
    exact Galois.twoPairs
  refine ⟨σ,σ',F.system,Q.y,Q'.y,ho,hc,localized_law F M Q,localized_law F M Q',
    fun _ _ hd => F.system.not_prime hd pairs, ?_, hp _ hn.1, hp _ hn.2.1, hp _ hn.2.2,
    twentyTwo_of_degree F.system.toDegree F.system.split_tate (hp _ hn.1)⟩
  intro a ha hu hne
  obtain ⟨n,hn,hw,h⟩ := F.system.proper_iff.mp ⟨ha,hu,hne⟩
  have hd : a ∣ tau^1 := by simpa using ha
  refine ⟨(F.system.irr_type_iff hd).mpr ⟨n,hn,hw,h⟩,
    F.system.not_prime hd pairs,?_⟩
  rw [← ho,← hc]
  refine ⟨n,⟨hn,hw,h⟩,?_⟩
  rintro m ⟨hm,hmw,hma⟩
  exact F.injective hm hmw hn hw (hma.symm.trans h)


end Numbers
end PeriodFactor
