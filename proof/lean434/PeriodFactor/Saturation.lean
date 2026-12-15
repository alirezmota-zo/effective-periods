import PeriodFactor.Primitive
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Saturation after splitting off polynomial variables

Multiplication by a nonzero class modulo a prime is injective. Flat base
change preserves this injection. In the coordinate presentation the
coefficient ring is a domain containing an embedded polynomial line.
It is torsion-free, hence flat, over that principal ideal domain. Adjoining
arbitrarily many polynomial variables preserves flatness by base change.
-/

noncomputable section
namespace PeriodFactor
open scoped TensorProduct
open MvPolynomial

/-- Flat base change preserves the saturation of a prime by any element
outside it, even if the extended ideal is no longer prime. -/
theorem flat_saturated {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (J : Ideal R) (hJ : J.IsPrime) {t : R} (ht : t ∉ J)
    (a : S) (ha : algebraMap R S t * a ∈ J.map (algebraMap R S)) :
    a ∈ J.map (algebraMap R S) := by
  letI : J.IsPrime := hJ
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S J
  have hmem (x : S) : x ∈ J.map (algebraMap R S) ↔ x ⊗ₜ[R] (1 : R ⧸ J) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (map_eq_zero_iff e e.injective).symm
  let f := LinearMap.lsmul R (R ⧸ J) t
  have hf : Function.Injective f := by
    have hn : algebraMap R (R ⧸ J) t ≠ 0 :=
      fun h => ht (Ideal.Quotient.eq_zero_iff_mem.mp h)
    intro x y h
    change t • x = t • y at h
    rw [Algebra.smul_def, Algebra.smul_def] at h
    exact mul_left_cancel₀ hn h
  apply (hmem a).mpr
  apply Module.Flat.lTensor_preserves_injective_linearMap f hf
  rw [map_zero, LinearMap.lTensor_tmul]
  change a ⊗ₜ[R] (t • (1 : R ⧸ J)) = 0
  rw [← TensorProduct.smul_tmul, Algebra.smul_def]
  exact (hmem _).mp ha

section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K R A B σ : Type*} [CommRing K] [IsDomain K] [IsBezout K]
    [CommRing R] [IsDomain R] [Algebra K R] [CommRing A] [CommRing B]

/-- A compatible polynomial presentation above an embedded Bézout domain
gives saturation by every element outside the given prime. -/
theorem polynomial_saturated (e : A ≃+* MvPolynomial σ R)
    (b : B ≃+* MvPolynomial σ K) (φ : B →+* A)
    (compat : ∀ r, e (φ r) = map (algebraMap K R) (b r))
    (hi : Function.Injective φ) (J : Ideal B) (hJ : J.IsPrime)
    {t : B} (ht : t ∉ J) (a : A) (ha : φ t * a ∈ J.map φ) :
    a ∈ J.map φ := by
  have hinj : Function.Injective (algebraMap K R) := by
    intro x y h
    apply MvPolynomial.C_injective σ K
    apply b.symm.injective
    apply hi
    apply e.injective
    rw [compat, compat, b.apply_symm_apply, b.apply_symm_apply, map_C, map_C, h]
  letI : Module.Flat K R := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    exact Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  letI : Module.Flat (MvPolynomial σ K) (MvPolynomial σ R) :=
    Module.Flat.isBaseChange K (MvPolynomial σ K) R (MvPolynomial σ R)
      (Algebra.IsPushout.out (R := K) (S := MvPolynomial σ K)
        (R' := R) (S' := MvPolynomial σ R))
  let f := MvPolynomial.map (σ := σ) (algebraMap K R)
  have hcomp : e.toRingHom.comp φ = f.comp b.toRingHom := RingHom.ext compat
  have hmap : (J.map φ).map e = (J.map b).map f := by
    change (J.map φ).map e.toRingHom = (J.map b.toRingHom).map f
    rw [Ideal.map_map, Ideal.map_map, hcomp]
  have hma := Ideal.mem_map_of_mem e ha
  rw [hmap, map_mul, compat] at hma
  letI : J.IsPrime := hJ
  have hbt : b t ∉ J.map b := fun h => ht (Ideal.apply_mem_of_equiv_iff.mp h)
  apply (Ideal.apply_mem_of_equiv_iff (f := e)).mp
  rw [hmap]
  exact flat_saturated (J.map b) (Ideal.map_isPrime_of_equiv b) hbt (e a) hma

end

/-- In particular the extension of a prime avoiding the distinguished
coordinate is saturated with respect to multiplication by τ. -/
theorem saturated {A k σ : Type*} [CommRing A] [IsDomain A] [Field k] [Algebra k A]
    {τ : A} {y : σ → A} (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) (hi : Function.Injective (present k τ y))
    (J : Ideal (Poly σ k)) (hJ : J.IsPrime) (havoid : X none ∉ J)
    (a : A) (ha : τ * a ∈ J.map (present k τ y).toRingHom) :
    a ∈ J.map (present k τ y).toRingHom := by
  letI := (Polynomial.aeval (R := k)
    (⟨τ,T.mem_base_of_fixed ht⟩ : T.coeffs hs)).toRingHom.toAlgebra
  apply polynomial_saturated (T.algSplit hs).symm.toRingEquiv
    (optionEquivRight k σ).toRingEquiv (present k τ y).toRingHom
    (Detection.presentation_compat T hs ht) hi J hJ havoid a
  change present k τ y (X none) * a ∈ _
  rwa [present_none]

end PeriodFactor
