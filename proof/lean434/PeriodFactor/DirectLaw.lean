import PeriodFactor.ScaleLaw
import PeriodFactor.ZeroSpecialization
import PeriodFactor.ScaleIndependent

/-!
# Numerical factorization from a divisor system and finite scaling tests

Finite scaling gives independence of the Tate variable. The two
irreducibles in its splitting detect the exceptional fibre directly.
An independent description of the units upgrades association to
proportionality over the field of algebraic numbers.
-/
noncomputable section
namespace PeriodFactor
namespace CM.System.Discrete
open MvPolynomial
variable {A k σ Γ : Type*} [CommRing A] [IsDomain A] [Field k] [Algebra k A]
    [CharZero A] {τ : A} [Nonempty Γ] {y : σ → A}
    [IsAlgClosed k]
    (S : CM.System τ Γ) (h0 : τ ≠ 0) (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) (M : FiniteMotion.Scales k τ)

include S M hs ht h0

/-- The fibre over zero is detected before localization. All other
prime ideals descend by flatness over the polynomial line. -/
theorem transfer (J : Ideal (Poly σ k)) (hJ : J.IsPrime) :
    (J.map (present k τ y).toRingHom).IsPrime ↔ X none ∉ J := by
  constructor
  · exact fun hp h => Curve.zero_specialization T hs ht h0 S.split_tate J hJ h hp
  · intro h
    exact Curve.prime_of_scales h0 T hs ht M J hJ
      (saturated T hs ht (Curve.scale_independent T hs ht h0 M) J hJ h)

theorem survives {p : Poly σ k} (hp : Prime p) (hpt : ¬ Associated p (X none)) :
    Prime (present k τ y p) := by
  have hne := (map_ne_zero_iff _ (Curve.scale_independent T hs ht h0 M)).mpr hp.ne_zero
  apply (Ideal.span_singleton_prime hne).mp
  have hJ := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have havoid : X none ∉ Ideal.span ({p} : Set (Poly σ k)) :=
    fun h => hpt (hp.irreducible.associated_of_dvd X_prime.irreducible
      (Ideal.mem_span_singleton.mp h))
  have h := (Discrete.transfer S h0 T hs ht M _ hJ).mpr havoid
  rw [Ideal.map_span, Set.image_singleton] at h
  exact h

theorem extension : ExtensionLaw k S y := by
  refine ⟨⟨T.coeffs hs, T.mem_base_of_fixed ht, T.algSplit hs, T.algSplit_X hs⟩,
    Curve.scale_independent T hs ht h0 M, Discrete.transfer S h0 T hs ht M, ?_, ?_⟩
  · intro p hp hn
    exact Discrete.survives S h0 T hs ht M (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp) hn
  · intro f hf
    obtain ⟨u,m,ps,hu,he,hps⟩ := decompose_mvPolynomial (X none) hf
    have hu' := (isUnit_iff_ne_zero.mpr hu).map (C : k →+* Poly σ k)
    have he' : Associated f (X none ^ m * ps.prod) := by
      rw [he, mul_assoc]
      exact associated_unit_mul_left _ _ hu'
    refine ⟨u,m,ps,hu,he,hps,extracted_exponent X_prime.irreducible he' hps,
      S.factorLaw ?_ ?_⟩
    · intro r hr
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      exact Discrete.survives S h0 T hs ht M (hps p hp).1 (hps p hp).2
    · simpa only [map_mul,map_pow,present_none,map_list_prod] using he'.map (present k τ y)

end CM.System.Discrete

/-- An explicit unit criterion converts a divisor label into an equality. -/
theorem CM.System.Discrete.classify {A k Γ : Type*} [CommRing A]
    [Field k] [Algebra k A] {τ : A} (S : CM.System τ Γ)
    (hu : ∀ a : A, IsUnit a ↔ ∃ u : kˣ, a = algebraMap k A ↑u)
    (m : ℕ) (x : A) :
    x ∣ τ^m ↔ ∃ (w : ℕ) (n : Γ → ℕ) (u : kˣ), S.ok n ∧ CM.Weight S.c w n ∧
      (∀ t, n t ≤ m) ∧ x = algebraMap k A ↑u * S.μ n := by
  constructor
  · intro hd
    obtain ⟨w,n,hn,hw,hle,ha⟩ := S.dvd_iff.mp hd
    obtain ⟨v,hv⟩ := ha.symm
    obtain ⟨u,he⟩ := (hu _).mp v.isUnit
    refine ⟨w,n,u,hn,hw,hle,?_⟩
    change S.μ n * ↑v = x at hv
    rw [← hv,he,mul_comm]
  · rintro ⟨w,n,u,hn,hw,hle,he⟩
    refine S.dvd_iff.mpr ⟨w,n,hn,hw,hle,?_⟩
    rw [he]
    exact associated_unit_mul_left _ _ (u.isUnit.map (algebraMap k A))

namespace Numbers
open Galois (Γ)
open MvPolynomial
variable {σ σ' : Type} {B : Subalgebra k ℂ}
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ

theorem system_law (S : CM.System tau Γ)
    (hu : ∀ a : P, IsUnit a ↔ ∃ u : kˣ, a = algebraMap k P ↑u)
    (M : FiniteMotion.Scales k tau)
    (Q : Coordinates B σ) : NumericalLaw B S Q.y := by
  have H := CM.System.Discrete.extension S tau_ne_zero Q.T Q.fixed Q.fixed_tau M
  let φ := present k tau Q.y
  have hi : Function.Injective (P.val.comp φ) := fun _ _ h => H.independent (Subtype.ext h)
  refine ⟨?_,?_,H,hu,CM.System.Discrete.classify S hu,?_⟩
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


/-- Finite scaling tests suffice for both numerical coordinate systems. -/
theorem target_of_system (S : CM.System tau Γ)
    (hc : S.c = Galois.c) (ho : S.ok = Galois.ok)
    (hu : ∀ a : P, IsUnit a ↔ ∃ u : kˣ, a = algebraMap k P ↑u)
    (M : FiniteMotion.Scales k tau)
    (Q : Coordinates zetaLog σ) (hn : Named Q.y) (Q' : Coordinates iterated σ') :
    Target := by
  have hp : ∀ a ∈ Set.range Q.y, Prime a := by
    rintro _ ⟨i,rfl⟩
    exact Q.T.prime_coord i
  have pairs : S.TwoPairs := by
    change ∃ u v, S.ok u ∧ CM.Weight S.c 1 u ∧ S.ok v ∧
      CM.Weight S.c 1 v ∧ u ≠ v ∧ u ≠ (fun x => 1 - v x)
    rw [ho,hc]
    exact Galois.twoPairs
  refine ⟨σ,σ',S,Q.y,Q'.y,ho,hc,system_law S hu M Q,system_law S hu M Q',
    fun _ _ hd => S.not_prime hd pairs, ?_, hp _ hn.1, hp _ hn.2.1, hp _ hn.2.2,
    twentyTwo_of_degree S.toDegree S.split_tate (hp _ hn.1)⟩
  intro a ha hunit hne
  obtain ⟨n,hn,hw,h⟩ := S.proper_iff.mp ⟨ha,hunit,hne⟩
  have hd : a ∣ tau^1 := by simpa using ha
  refine ⟨(S.irr_type_iff hd).mpr ⟨n,hn,hw,h⟩,
    S.not_prime hd pairs,?_⟩
  rw [← ho,← hc]
  refine ⟨n,⟨hn,hw,h⟩,?_⟩
  rintro m ⟨hm,hmw,hma⟩
  exact S.inj hm hmw hn hw (hma.symm.trans h)


end Numbers
end PeriodFactor
