import PeriodFactor.Target
import PeriodFactor.PathSystem
import PeriodFactor.ScalarProjection

/-!
# Numerical conclusion from individual polynomial paths

We do not need a basis, an eigenspace decomposition or a spanning
description of all invariants. We obtain an auxiliary coefficient test
from just one of the paths. In the last theorem only one family needs
coefficients in an embedded scalar extension.
-/
noncomputable section
namespace PeriodFactor
namespace Detection
open MvPolynomial
variable {A k σ Γ D I : Type*} [CommRing A] [IsDomain A] [Field k] [Algebra k A]
    [CommRing D] [IsDomain D] [CharZero D] {τ : A} [Nonempty Γ] {y : σ → A}

/-- The chosen factor is fixed by at least one grading. -/
theorem path_zero_index (F : CM.Paths k D I Γ τ) {x : A}
    (hd : x ∣ τ) (hi : Irreducible x) :
    ∃ u : Γ, F.T u x = Polynomial.C (F.ι x) := by
  have h : x ∣ τ ^ 1 := by simpa using hd
  obtain ⟨n,hn,hw,hx⟩ := (F.system.irr_type_iff h).mp hi
  obtain ⟨v⟩ := ‹Nonempty Γ›
  have he := hw v
  obtain ⟨u,hu⟩ : ∃ u, n u = 0 := by
    by_cases hv : n v = 0
    · exact ⟨v,hv⟩
    · exact ⟨F.system.c v,by omega⟩
  exact ⟨u,by rw [F.scale_assoc hn hw hx u,hu,Polynomial.monomial_zero_left]⟩

/-- The orbit parameter is divided by the nonzero image of τ. -/
theorem path_detector (F : CM.Paths k D I Γ τ) (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ)
    {x : A} (hd : x ∣ τ) (hi : Irreducible x) :
    Detected (present k τ y).toRingHom x := by
  obtain ⟨u,hu⟩ := path_zero_index F hd hi
  have hx : x ∈ T.base := by
    obtain ⟨z,hz⟩ := hd
    let t : T.base := ⟨τ,T.mem_base_of_fixed ht⟩
    have htz : t ≠ 0 := fun h => F.nz_tau (congrArg Subtype.val h)
    have h : T.encode x * T.encode z = C t := by
      rw [← map_mul,← hz]
      exact T.encode_base t
    have he := (constant_factors htz h).1
    have he' := congrArg T.decode he
    rw [T.decode_encode,T.decode_C] at he'
    exact he' ▸ (eval 0 (T.encode x)).property
  let j := algebraMap D (FractionRing D)
  let g := j.comp F.ι
  letI : Algebra k (FractionRing D) := (g.comp (algebraMap k A)).toAlgebra
  have hg : Function.Injective g := (IsFractionRing.injective D (FractionRing D)).comp F.embedding
  have ht0 := (map_ne_zero_iff _ hg).mpr F.nz_tau
  have hx0 := (map_ne_zero_iff _ hg).mpr hi.ne_zero
  let q : A →+* MvPolynomial (Option σ) (FractionRing D) :=
    (Polynomial.eval₂RingHom (C.comp j) (C (g τ)⁻¹ * X none)).comp (F.T u)
  have hq (a : A) (ha : F.T u a = Polynomial.C (F.ι a)) : q a = C (g a) := by
    simp only [q,RingHom.comp_apply,ha,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,g]
  have hc (c : k) : q (algebraMap k A c) = C (algebraMap k (FractionRing D) c) := by
    change q (algebraMap k A c) = C (g (algebraMap k A c))
    apply hq
    by_cases h : c = 0
    · simp [h]
    exact F.unit_constant _ ((isUnit_iff_ne_zero.mpr h).map (algebraMap k A))
  have hτ : q τ = X none := by
    rw [show q τ = _ from RingHom.comp_apply _ _ τ,
      F.scale_assoc (F.const_ok 1) (w := 2) (fun _ => rfl) F.tate u,
      Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,pow_one]
    change C (g τ) * (C (g τ)⁻¹ * X none) = _
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ht0,map_one,one_mul]
  exact from_grading T hs ht q hc hτ hx (hq x hu) hx0

/-- Both coefficient tests follow directly from the two polynomial actions. -/
theorem path_split (F : CM.Paths k D I Γ τ) (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) :
    ∃ x z, x * z = (present k τ y).toRingHom (X none) ∧
      Detected (present k τ y).toRingHom x ∧ Detected (present k τ y).toRingHom z := by
  obtain ⟨x,z,hxz,hx,hz⟩ := F.system.split_tate
  exact ⟨x,z,hxz.symm.trans (present_none y).symm,
    path_detector F T hs ht ⟨z,hxz⟩ hx,
    path_detector F T hs ht ⟨x,hxz.trans (mul_comm _ _)⟩ hz⟩


end Detection

namespace Numbers
open MvPolynomial
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
variable {σ Γ D E ι I : Type} [Nonempty Γ]
    [CommRing D] [IsDomain D] [Algebra k D] [CommRing E] [IsDomain E] [CharZero E]
    {B : Subalgebra k ℂ}

theorem numerical_of_paths (C₀ : Chart B σ D ι) (F : CM.Paths k E I Γ tau) :
    NumericalLaw B F.system C₀.y := by
  have H := extensionLaw F.system C₀.T C₀.fixed C₀.fixed_tau C₀.scaling
  let φ := present k tau C₀.y
  have hi : Function.Injective (P.val.comp φ) := fun _ _ h => H.independent (Subtype.ext h)
  refine ⟨?_,?_,H,fun _ => F.units_iff,fun _ _ => F.classify,?_⟩
  · rw [← C₀.image_eq]
    rintro _ ⟨p,rfl⟩
    exact (φ p).property
  · have aux : ∀ (T : Subalgebra k ℂ), (P.val.comp φ).range = T →
        ∃ e : Poly σ k ≃ₐ[k] T, ∀ p, (e p : ℂ) = (φ p : ℂ) := by
      rintro _ rfl
      exact ⟨AlgEquiv.ofInjective _ hi,fun _ => rfl⟩
    exact aux B C₀.image_eq
  · intro a ha hn
    rw [← C₀.image_eq] at ha
    obtain ⟨f,hf⟩ := ha
    have he : φ f = a := Subtype.ext hf
    have hne : f ≠ 0 := by
      intro h
      apply hn
      rw [← he,h,map_zero]
    obtain ⟨_,m,ps,_,_,_,_,h⟩ := H.law f hne
    rw [← he]
    exact ⟨m,ps.map φ,h⟩


end Numbers
namespace Numbers
open Galois (Γ)
open MvPolynomial
variable {σ σ' I D Ω : Type} [Field D] [Algebra k D] [CharZero D] {B : Subalgebra k ℂ}

omit [CharZero D] in
/-- This construction takes a single projected path and arbitrary other
tests. It makes no use of a simultaneous grading on the invariants. -/
theorem path_line (F : CM.Paths k D I Γ tau)
    (hs : ∀ c : k, F.ι (algebraMap k P c) = algebraMap k D c)
    (R : Projection k tau F.ι (F.T Galois.inclusion)) :
    ∃ ι : Type, Nonempty (Line k D ι tau) := by
  obtain ⟨ι,b,d,hd,hb,hm⟩ := adapted_basis R.U R.monotone
  refine ⟨ι,R.line_exists b d hd hb hm
    ((map_ne_zero_iff F.ι F.embedding).mpr tau_ne_zero) (F.at_one _) ?_ ?_⟩
  · rw [F.scale_assoc (F.const_ok 1) (w := 2) (fun _ => rfl) F.tate,
        Polynomial.C_mul_X_eq_monomial]
  · intro c
    by_cases h : c = 0
    · simp [h]
    rw [F.unit_constant _ ((isUnit_iff_ne_zero.mpr h).map _),hs]


theorem path_law (F : CM.Paths k D I Γ tau)
    (L0 : ∃ ι : Type, Nonempty (Line k D ι tau))
    (Q : Coordinates B σ) : NumericalLaw B F.system Q.y := by
  obtain ⟨ι,⟨L⟩⟩ := L0
  let Hs : Scaling k D ι (present k tau Q.y).toRingHom (X none) := {
    basis := L.b
    F := L.lift Q.T
    base := L.lift_present Q.T Q.fixed Q.fixed_tau
    expand := fun a => by
      obtain ⟨s,p,_,ha,hg⟩ := L.expand_all Q.T Q.fixed Q.fixed_tau a
      exact ⟨s,L.reconstruct Q.T,p,L.d,ha,hg⟩
    split := Detection.path_split F Q.T Q.fixed Q.fixed_tau }
  exact numerical_of_paths (B := B) ⟨Q.y,Q.T,Q.fixed,Q.fixed_tau,Hs,Q.image_eq⟩ F


open scoped TensorProduct

theorem target_of_paths [CommRing Ω] [Nontrivial Ω] [Algebra k Ω]
    (F : CM.Paths k D I Γ tau) (hc : F.c = Galois.c) (ho : F.ok = Galois.ok)
    (e : Ω ⊗[k] P →ₐ[k] D) (he : Function.Injective e)
    (hj : ∀ a, F.ι a = e (1 ⊗ₜ[k] a))
    (hH : ∀ a n, (F.T Galois.inclusion a).coeff n ∈ Set.range e)
    (Q : Coordinates zetaLog σ) (hn : Named Q.y) (Q' : Coordinates iterated σ') :
    Target := by
  have line := path_line F (fun c => by
    rw [hj]
    exact (e.comp (Algebra.TensorProduct.includeRight : P →ₐ[k] Ω ⊗[k] P)).commutes c)
    (Projection.of_scalar_extension tau e he (fun a => (hj a).symm) hH)
  have hp : ∀ a ∈ Set.range Q.y, Prime a := by
    rintro _ ⟨i,rfl⟩
    exact Q.T.prime_coord i
  have pairs : F.system.TwoPairs := by
    change ∃ u v, F.ok u ∧ CM.Weight F.c 1 u ∧ F.ok v ∧
      CM.Weight F.c 1 v ∧ u ≠ v ∧ u ≠ (fun x => 1 - v x)
    rw [ho,hc]
    exact Galois.twoPairs
  refine ⟨σ,σ',F.system,Q.y,Q'.y,ho,hc,path_law F line Q,path_law F line Q',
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
