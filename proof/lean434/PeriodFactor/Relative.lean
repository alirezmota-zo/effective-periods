import PeriodFactor.Ideal

/-!
# Prime extension with a distinguished coordinate

Write φ : B → A and t : B. After a change of coordinates an element of A
can be expanded in a k-basis of a second domain D with coefficients of
the form t^d p. Putting the unscaled coefficients p back in A reconstructs
the element. This allows the basis to live on a larger space admitting an
additive retraction. No assumption about ideals in the conclusion is needed.
-/
open scoped TensorProduct
noncomputable section
namespace PeriodFactor

variable {k A B D ι : Type*} [Field k] [CommRing A] [CommRing B]
  [CommRing D] [Algebra k D] [Algebra k B] {φ : B →+* A} {t : B}

/-- An element detected by a coefficient functional taking value one. -/
def Detected (φ : B →+* A) (a : A) : Prop :=
  ∃ L : A →+ B, L a = 1 ∧ ∀ r x, L (φ r * x) = r * L x

theorem Detected.survive {a : A} (ha : Detected φ a)
    (J : Ideal B) (hJ : J.IsPrime) : a ∉ J.map φ := by
  obtain ⟨L, hL, hmul⟩ := ha
  have aux : ∀ x ∈ J.map φ, ∀ y, L (x * y) ∈ J := by
    intro x hx
    refine Submodule.span_induction (s := φ '' (J : Set B))
      (p := fun z _ => ∀ y, L (z * y) ∈ J) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨b, hb, rfl⟩ y
      rw [hmul]
      exact J.mul_mem_right _ hb
    · intro y
      simp
    · intro u v _ _ hu hv y
      rw [add_mul, map_add]
      exact J.add_mem (hu y) (hv y)
    · intro r z _ hz y
      rw [smul_eq_mul, mul_comm r z, mul_assoc]
      exact hz _
  intro h
  apply hJ.one_notMem
  simpa only [mul_one, hL] using aux a h 1

/-- A scaled coordinate system and two coefficient tests at zero. -/
structure Scaling (k D ι : Type*) [Field k] [CommRing D] [Algebra k D] [Algebra k B]
    (φ : B →+* A) (t : B) where
  basis : Module.Basis ι k D
  F : A →+* D ⊗[k] B
  base : ∀ b, F (φ b) = 1 ⊗ₜ[k] b
  expand : ∀ a : A, ∃ (s : Finset ι) (u : ι → A) (p : ι → B) (d : ι → ℕ),
    a = ∑ i ∈ s, u i * φ (p i) ∧
    F a = ∑ i ∈ s, basis i ⊗ₜ[k] (t ^ d i * p i)
  split : ∃ x y, x * y = φ t ∧ Detected φ x ∧ Detected φ y

namespace Scaling
variable (H : Scaling k D ι φ t)

def reduction (J : Ideal B) : A →+* D ⊗[k] (B ⧸ J) :=
  (Algebra.TensorProduct.map (AlgHom.id k D) (Ideal.Quotient.mkₐ k J)).toRingHom.comp H.F

theorem reduction_base (J : Ideal B) (b : B) :
    H.reduction J (φ b) = 1 ⊗ₜ[k] (Ideal.Quotient.mk J b) := by
  simp only [reduction, RingHom.comp_apply, H.base, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, Algebra.TensorProduct.map_tmul]
  rfl

private theorem coeff_zero {Q : Type*} [CommRing Q] [Algebra k Q]
    (b : Module.Basis ι k D) {s : Finset ι} {f : ι → Q}
    (h : ∑ j ∈ s, b j ⊗ₜ[k] f j = 0) {i} (hi : i ∈ s) : f i = 0 := by
  classical
  have hh := congrArg (fun z : D ⊗[k] Q =>
    TensorProduct.equivFinsuppOfBasisLeft b z i) h
  rw [map_sum, Finsupp.finset_sum_apply, map_zero, Finsupp.zero_apply,
    Finset.sum_eq_single_of_mem i hi] at hh
  · simpa only [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, one_smul] using hh
  · intro j _ hji
    simp only [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji), zero_smul]

/-- Exact kernel on any prime away from t. -/
theorem map_eq_kernel (J : Ideal B) (hJ : J.IsPrime) (ht : t ∉ J) :
    J.map φ = RingHom.ker (H.reduction J) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
  · intro b hb
    change H.reduction J (φ b) = 0
    rw [H.reduction_base, Ideal.Quotient.eq_zero_iff_mem.mpr hb, TensorProduct.tmul_zero]
  · intro a ha
    obtain ⟨s, u, p, d, hsum, him⟩ := H.expand a
    have hh : ∑ i ∈ s, H.basis i ⊗ₜ[k] (Ideal.Quotient.mk J (t ^ d i * p i)) = 0 := by
      change H.reduction J a = 0 at ha
      unfold reduction at ha
      rw [RingHom.comp_apply, him, map_sum] at ha
      simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk] using ha
    rw [hsum]
    refine Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ ?_)
    have hz := coeff_zero H.basis (f := fun j => Ideal.Quotient.mk J (t ^ d j * p j)) hh hi
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hz
    exact (hJ.mem_or_mem hmem).resolve_left (fun h => ht (hJ.mem_of_pow_mem _ h))

include H

theorem prime_iff [IsAlgClosed k] [IsDomain D] (J : Ideal B) (hJ : J.IsPrime) :
    (J.map φ).IsPrime ↔ t ∉ J := by
  constructor
  · intro hP ht
    obtain ⟨x, y, hxy, hx, hy⟩ := H.split
    have hz : x * y ∈ J.map φ := hxy.symm ▸ Ideal.mem_map_of_mem φ ht
    exact (hP.mem_or_mem hz).elim (hx.survive J hJ) (hy.survive J hJ)
  · intro ht
    letI : J.IsPrime := hJ
    haveI : IsDomain (D ⊗[k] (B ⧸ J)) := IdealTransfer.tensor_domain
    rw [H.map_eq_kernel J hJ ht]
    exact RingHom.ker_isPrime _

theorem injective : Function.Injective φ := by
  intro a b h
  obtain ⟨x, _, _, ⟨L, hL, hmul⟩, _⟩ := H.split
  have e := congrArg (fun z => L (z * x)) h
  simpa only [hmul, hL, mul_one] using e

theorem prime_element [IsAlgClosed k] [IsDomain D] [IsDomain B]
    (ht : Irreducible t) {p : B} (hp : Prime p) (hpt : ¬ Associated p t) :
    Prime (φ p) := by
  have hne := (map_ne_zero_iff φ H.injective).mpr hp.ne_zero
  apply (Ideal.span_singleton_prime hne).mp
  have hJ := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have havoid : t ∉ Ideal.span ({p} : Set B) :=
    fun h => hpt (hp.irreducible.associated_of_dvd ht (Ideal.mem_span_singleton.mp h))
  have ht' := (H.prime_iff _ hJ).mpr havoid
  rwa [Ideal.map_span, Set.image_singleton] at ht'

end Scaling
end PeriodFactor
