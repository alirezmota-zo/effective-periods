import PeriodFactor.Algebra
import PeriodFactor.Descent
import PeriodFactor.Infinitesimal
import PeriodFactor.Ideal

/-!
# Algebraic conclusions of the numerical-period argument

All hypotheses appear in the theorem statement. In particular, application to
actual periods requires construction of the substitutions, and preservation of
the kernel of period evaluation. No new axioms are introduced.
-/
namespace PeriodFactor
open MvPolynomial
open scoped TensorProduct
noncomputable section
variable {k A B ι : Type*} [Field k] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] {y : ι → A}

def Conclusions (k : Type*) [Field k] {D : Type*} [CommRing D] [Algebra k D]
    (w : ι → D) (τ : D) : Prop :=
  (∃ R : Subalgebra k D, τ ∈ R ∧
     ∃ e : (R ⊗[k] MvPolynomial ι k) ≃ₐ[k] D,
       ∀ (r : R) (p : MvPolynomial ι k), e (r ⊗ₜ[k] p) = (r : D) * aeval w p) ∧
  Function.Injective (aeval w : MvPolynomial ι k →ₐ[k] D) ∧
  (∀ i, Prime (w i)) ∧
  (∀ I : Ideal (MvPolynomial ι k),
    (I.map (aeval w).toRingHom).comap (aeval w).toRingHom = I) ∧
  (∀ I : Ideal (MvPolynomial ι k), I.IsPrime → (I.map (aeval w).toRingHom).IsPrime)

theorem principal [IsAlgClosed k] [IsDomain A] (T : Transport y)
    (hf : ∀ t : k, T.rev (algebraMap k A t) = C (algebraMap k A t))
    {τ : A} (hτ : T.rev τ = C τ) : Conclusions k y τ := by
  let e := (T.algSplit hf).toRingEquiv
  have hcomp : (aeval (R := k) y).toRingHom =
      e.toRingHom.comp (MvPolynomial.map (algebraMap k (T.coeffs hf))) := by
    exact RingHom.ext fun p => (T.algSplit_map hf p).symm
  refine ⟨T.factorization hf hτ, T.independent hf, T.prime_coord, ?_, ?_⟩
  · intro I
    rw [hcomp]
    exact contract_baseChange_equiv e I
  · intro I hI
    rw [hcomp]
    exact prime_baseChange_equiv e I

/-- It suffices that *the chosen* two transformations preserve all relations.
Injectivity of the homomorphism from formal symbols is not necessary. -/
theorem principal_of_stable [IsAlgClosed k] [IsDomain B] (T : Transport y)
    (hf : ∀ t : k, T.rev (algebraMap k A t) = C (algebraMap k A t))
    {τ : A} (hτ : T.rev τ = C τ) (π : A →ₐ[k] B) (onto : Function.Surjective π)
    (h : Transport.Stable π.toRingHom T) : Conclusions k (π ∘ y) (π τ) := by
  obtain ⟨U, _, hr⟩ := (Transport.descends_iff π.toRingHom onto T).mp h
  apply principal U
  · intro t
    have he : π.toRingHom (algebraMap k A t) = algebraMap k B t := π.commutes t
    rw [← he, hr, hf, map_C]
  · change U.rev (π.toRingHom τ) = C (π.toRingHom τ)
    rw [hr, hτ, map_C]

/-- Given the Euler recurrences, checking the first variations is enough. -/
theorem principal_of_first_order [IsAlgClosed k] [IsDomain B] [CharZero B] (T : Transport y)
    (hf : ∀ t : k, T.rev (algebraMap k A t) = C (algebraMap k A t))
    {τ : A} (hτ : T.rev τ = C τ) (π : A →ₐ[k] B) (onto : Function.Surjective π)
    (D : ι → A → A) (ef : EulerData T.fwd D) (er : EulerData T.rev (fun i a => -D i a))
    (hd : ∀ i a, π a = 0 → π (D i a) = 0) : Conclusions k (π ∘ y) (π τ) :=
  principal_of_stable T hf hτ π onto ((stable_iff_first_order π.toRingHom T ef er).mpr hd)
end
end PeriodFactor
