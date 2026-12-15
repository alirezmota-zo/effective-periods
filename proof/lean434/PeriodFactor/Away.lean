import PeriodFactor.Curve
import PeriodFactor.TensorSection
import PeriodFactor.LocalizedContraction
import PeriodFactor.PathLaw
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Descent using only a curve over the localized period ring

If the coordinate ideal is saturated for multiplication by τ, its
extension can be tested after localization. We retain the two detection
tests in the original ring to handle ideals containing τ.
-/
noncomputable section
namespace PeriodFactor
namespace Curve
open MvPolynomial
open scoped TensorProduct
variable {k A Ω σ : Type*} [Field k] [CommRing A] [Algebra k A]
    [CommRing Ω] [Algebra k Ω] {τ : A} {y : σ → A}

abbrev Over (k Ω : Type*) [Field k] [Algebra k A] [CommRing Ω] [Algebra k Ω] (τ : A) :=
  Ω ⊗[k] Localization.Away τ

open LocalizedContraction

/-- The curve may have arbitrary denominator powers of τ in its coefficients. -/
structure LocalCurve (k Ω : Type*) [Field k] [Algebra k A] [CommRing Ω] [Algebra k Ω]
    (τ : A) where
  H : A →ₐ[k] Polynomial (Over k Ω τ)
  at_one : ∀ a, (H a).eval 1 = j k Ω τ a
  tate : H τ = Polynomial.C (j k Ω τ τ) * Polynomial.X

theorem unit_image (k Ω : Type*) [Field k] [Algebra k A] [CommRing Ω] [Algebra k Ω] (τ : A) :
    IsUnit (j k Ω τ τ) :=
  (IsLocalization.Away.algebraMap_isUnit τ (S := Localization.Away τ)).map
    (Algebra.TensorProduct.includeRight : Localization.Away τ →ₐ[k] Over k Ω τ)

theorem prime_of_saturated [IsDomain A] [IsDomain Ω] [IsAlgClosed k]
    (h0 : τ ≠ 0) (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) (M : LocalCurve k Ω τ)
    (J : Ideal (Poly σ k)) (hJ : J.IsPrime)
    (sat : ∀ a, τ*a ∈ J.map (present k τ y).toRingHom → a ∈ J.map (present k τ y).toRingHom) :
    (J.map (present k τ y).toRingHom).IsPrime := by
  letI : IsDomain (Localization.Away τ) := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  letI : IsDomain (Over k Ω τ) := IdealTransfer.tensor_domain
  letI : J.IsPrime := hJ
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv'.mp (unit_image k Ω τ)
  refine TensorSection.prime _ (chart T M.H v hs) (AlgHom.id k _) (j k Ω τ) J
    (chart_base T hs ht _ _ v hv M.tate)
    (chart_back T hs _ _ v hv M.at_one) ?_
  intro a ha
  apply contract k Ω _ sat a
  rw [Ideal.map_map]
  exact ha

end Curve

namespace CM.Paths
open MvPolynomial
variable {A k σ Γ D I : Type*} [CommRing A] [IsDomain A] [Field k] [Algebra k A]
    [CommRing D] [IsDomain D] [CharZero D] {τ : A} [Nonempty Γ] {y : σ → A}
    (F : Paths k D I Γ τ) (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ)

include F hs ht

theorem injective_present : Function.Injective (present k τ y) := by
  intro a b h
  obtain ⟨x, _, _, ⟨L, hL, hmul⟩, _⟩ := Detection.path_split F T hs ht
  have e := congrArg (fun z => L (z * x)) h
  change L ((present k τ y).toRingHom a * x) = L ((present k τ y).toRingHom b * x) at e
  simpa only [hmul,hL,mul_one] using e

theorem zero_fibre (J : Ideal (Poly σ k)) (hJ : J.IsPrime) (h : X none ∈ J) :
    ¬ (J.map (present k τ y).toRingHom).IsPrime := by
  intro hp
  obtain ⟨x,z,hxz,hx,hz⟩ := Detection.path_split F T hs ht
  have hh : x * z ∈ J.map (present k τ y).toRingHom := hxz.symm ▸ Ideal.mem_map_of_mem _ h
  exact (hp.mem_or_mem hh).elim (hx.survive J hJ) (hz.survive J hJ)

end CM.Paths
end PeriodFactor
