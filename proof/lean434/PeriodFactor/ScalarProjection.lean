import PeriodFactor.Normalize
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Projection for a polynomial map after extension of scalars

For any field k one can project Ω ⊗[k] A back to A, compatibly with
multiplication by every element of A. An embedding of this algebra into
a larger field lets us use the resulting projection on its image.
No compatibility of the projection on the complement is needed or asserted.
-/
noncomputable section
namespace PeriodFactor.Projection
open scoped TensorProduct
variable {k Ω A D : Type*} [Field k] [CommRing Ω] [Algebra k Ω]
    [CommRing A] [Algebra k A] [Field D] [Algebra k D]

/-- Contraction along the scalar embedding by a k-linear left inverse. -/
def contract (k Ω A : Type*) [Field k] [CommRing Ω] [Algebra k Ω]
    [CommRing A] [Algebra k A] : Ω ⊗[k] A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap.comp
    (TensorProduct.map (Algebra.linearMap k Ω).leftInverse (LinearMap.id : A →ₗ[k] A))

theorem contract_tmul (c : Ω) (a : A) :
    contract k Ω A (c ⊗ₜ[k] a) = (Algebra.linearMap k Ω).leftInverse c • a := by
  simp only [contract, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul]

theorem contract_mul (z : Ω ⊗[k] A) (a : A) :
    contract k Ω A (z * (1 ⊗ₜ[k] a)) = contract k Ω A z * a := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, contract_tmul,
      contract_tmul, smul_mul_assoc]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]

variable [Nontrivial Ω]

theorem contract_one (k Ω : Type*) [Field k] [CommRing Ω] [Nontrivial Ω] [Algebra k Ω]
    [Algebra k A] (a : A) :
    contract k Ω A (1 ⊗ₜ[k] a) = a := by
  have hinj : Function.Injective (Algebra.linearMap k Ω) := (algebraMap k Ω).injective
  have h := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj) 1
  rw [Algebra.linearMap_apply, map_one] at h
  rw [contract_tmul, h, one_smul]

/-- Existence needs only that the coefficients belong to an embedded scalar
extension of A. In particular there is no group law required of H. -/
def of_scalar_extension {j : A →+* D} {H : A →+* Polynomial D} (τ : A)
    (e : Ω ⊗[k] A →ₐ[k] D) (he : Function.Injective e)
    (hj : ∀ a, e (1 ⊗ₜ[k] a) = j a)
    (hH : ∀ a n, (H a).coeff n ∈ Set.range e) :
    Projection k τ j H := by
  let r := (contract k Ω A).comp e.toLinearMap.leftInverse
  have hr (z : Ω ⊗[k] A) : r (e z) = contract k Ω A z := by
    have hlin : Function.Injective e.toLinearMap := he
    exact congrArg (contract k Ω A)
      (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hlin) z)
  refine ⟨LinearMap.range e.toLinearMap, r, ?_, ?_, ?_, hH⟩
  · intro a
    rw [← hj, hr, contract_one]
  · rintro _ ⟨x, rfl⟩
    refine ⟨x * (1 ⊗ₜ[k] τ), ?_⟩
    change e _ = e x * j τ
    rw [map_mul, hj]
  · rintro _ ⟨x, rfl⟩
    change r (e x * j τ) = r (e x) * τ
    rw [← hj, ← map_mul, hr, hr, contract_mul]

/-- Applying a polynomial map and then embedding all of its coefficients
in a field automatically supplies the needed projection. -/
def of_polynomial (τ : A) (e : Ω ⊗[k] A →ₐ[k] D) (he : Function.Injective e)
    (G : A →+* Polynomial (Ω ⊗[k] A)) :
    Projection k τ
      (e.toRingHom.comp (Algebra.TensorProduct.includeRight : A →ₐ[k] Ω ⊗[k] A).toRingHom)
      ((Polynomial.mapRingHom e.toRingHom).comp G) := by
  apply of_scalar_extension τ e he (fun _ => rfl)
  intro a n
  exact ⟨(G a).coeff n, (Polynomial.coeff_map e.toRingHom n).symm⟩

section
variable [IsDomain (Ω ⊗[k] A)]

/-- Canonical field for the coefficient extension. A domain structure
is available by geometric integrality over an algebraically closed field. -/
def toFraction (k Ω A : Type*) [Field k] [CommRing Ω] [Algebra k Ω]
    [CommRing A] [Algebra k A] [IsDomain (Ω ⊗[k] A)] :
    Ω ⊗[k] A →ₐ[k] FractionRing (Ω ⊗[k] A) :=
  IsScalarTower.toAlgHom k _ _

def of_fraction (τ : A) (G : A →+* Polynomial (Ω ⊗[k] A)) :
    Projection k τ
      ((toFraction k Ω A).toRingHom.comp
        (Algebra.TensorProduct.includeRight : A →ₐ[k] Ω ⊗[k] A).toRingHom)
      ((Polynomial.mapRingHom (toFraction k Ω A).toRingHom).comp G) :=
  of_polynomial τ (toFraction k Ω A) (IsFractionRing.injective _ _) G
end
end PeriodFactor.Projection

namespace PeriodFactor.Projection
noncomputable section
variable {k A D : Type*} [Field k] [CommRing A] [Algebra k A] [Field D] [Algebra k D]

/-- If the coefficient values already lie in the original ring, no scalar
extension is necessary. -/
def of_range {H : A →+* Polynomial D} (τ : A) (j : A →ₐ[k] D) (hj : Function.Injective j)
    (hH : ∀ a n, (H a).coeff n ∈ Set.range j) :
    Projection k τ j.toRingHom H := by
  have back : ∀ a, j.toLinearMap.leftInverse (j a) = a :=
    LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (show Function.Injective j.toLinearMap from hj))
  refine ⟨LinearMap.range j.toLinearMap, j.toLinearMap.leftInverse, back, ?_, ?_, hH⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x * τ, map_mul j x τ⟩
  · rintro _ ⟨x, rfl⟩
    change j.toLinearMap.leftInverse (j x * j τ) = j.toLinearMap.leftInverse (j x) * τ
    rw [← map_mul, back, back]

/-- For any polynomial family over A itself, use its fraction field. -/
def of_base [IsDomain A] (k : Type*) [Field k] [Algebra k A] (τ : A)
    (G : A →+* Polynomial A) :
    Projection k τ (algebraMap A (FractionRing A))
      ((Polynomial.mapRingHom (algebraMap A (FractionRing A))).comp G) := by
  apply of_range τ (IsScalarTower.toAlgHom k A (FractionRing A))
    (IsFractionRing.injective A (FractionRing A))
  intro a n
  exact ⟨(G a).coeff n, (Polynomial.coeff_map (algebraMap A (FractionRing A)) n).symm⟩

end
end PeriodFactor.Projection
