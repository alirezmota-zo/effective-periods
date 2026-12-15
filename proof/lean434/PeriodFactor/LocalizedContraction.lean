import PeriodFactor.ScalarProjection
import Mathlib.RingTheory.Localization.Ideal

/-!
# Extension and contraction after localization and change of scalars

For any commutative k-algebra A and nonzero commutative k-algebra Ω, the
preimage of the extension of I to Ω ⊗ A[1/t] consists exactly of the
elements whose product with a power of t belongs to I.
-/

namespace PeriodFactor.LocalizedContraction
noncomputable section
open scoped TensorProduct
variable (k Ω : Type*) [Field k] [CommRing Ω] [Algebra k Ω]
  {A : Type*} [CommRing A] [Algebra k A]

/-- Localize at t, then extend scalars from k to Ω. -/
def j (t : A) : A →ₐ[k] Ω ⊗[k] Localization.Away t :=
  Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom k A (Localization.Away t))

/-- Scalar projection carries the extended ideal into the original ideal. -/
theorem project (I : Ideal A) {z : Ω ⊗[k] A}
    (hz : z ∈ I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] Ω ⊗[k] A).toRingHom) :
    Projection.contract k Ω A z ∈ I := by
  have aux : ∀ w, Projection.contract k Ω A (w * z) ∈ I := by
    unfold Ideal.map Ideal.span at hz
    induction hz using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      intro w
      change Projection.contract k Ω A (w * (1 ⊗ₜ[k] a)) ∈ I
      rw [Projection.contract_mul]
      exact I.mul_mem_left _ ha
    | zero => simp
    | add x y _ _ hx hy =>
      intro w
      rw [mul_add,map_add]
      exact I.add_mem (hx w) (hy w)
    | smul c x _ hx =>
      intro w
      rw [smul_eq_mul,← mul_assoc]
      exact hx _
  simpa using aux 1

variable [Nontrivial Ω] {t : A}

theorem mem_map_iff (I : Ideal A) (a : A) :
    j k Ω t a ∈ I.map (j k Ω t).toRingHom ↔ ∃ n : ℕ, t ^ n * a ∈ I := by
  let f := algebraMap A (Localization.Away t)
  let g := (Algebra.TensorProduct.includeRight :
    Localization.Away t →ₐ[k] Ω ⊗[k] Localization.Away t).toRingHom
  change g (f a) ∈ I.map (g.comp f) ↔ _
  rw [← Ideal.map_map]
  have eq : g (f a) ∈ (I.map f).map g ↔ f a ∈ I.map f := by
    refine ⟨fun ha => ?_,Ideal.mem_map_of_mem g⟩
    have hc := project k Ω (I.map f) ha
    change Projection.contract k Ω _ (1 ⊗ₜ[k] f a) ∈ _ at hc
    rwa [Projection.contract_one] at hc
  rw [eq, IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers t) (Localization.Away t)]
  constructor
  · rintro ⟨m,hm,h⟩
    obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff m t).mp hm
    exact ⟨n,h⟩
  · rintro ⟨n,hn⟩
    exact ⟨_,(Submonoid.mem_powers_iff _ _).mpr ⟨n,rfl⟩,hn⟩

/-- One-step saturation suffices for exact contraction. -/
theorem contract (I : Ideal A) (h : ∀ a, t * a ∈ I → a ∈ I) (a : A) :
    j k Ω t a ∈ I.map (j k Ω t).toRingHom → a ∈ I := by
  rw [mem_map_iff]
  rintro ⟨n,hn⟩
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hn
    exact ih (h _ hn)

end
end PeriodFactor.LocalizedContraction
