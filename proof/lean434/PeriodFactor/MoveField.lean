import PeriodFactor.Automorphism
import PeriodFactor.HarmonicOdd
import Mathlib.RingTheory.Localization.Integral

/-!
# Moving a transcendental number over a subalgebra

Embed the fraction field of the subalgebra into ℂ and translate a
transcendence basis containing the chosen element.
-/

noncomputable section
namespace PeriodFactor.Numbers

private theorem translate_aux {S : Type} [CommRing S] [IsDomain S] [Algebra S ℂ]
    (hi : Function.Injective (algebraMap S ℂ)) {z : ℂ} (h : Transcendental S z) :
    ∃ σ : ℂ ≃ₐ[S] ℂ, σ z = z + 1 := by
  let f : FractionRing S →+* ℂ := IsFractionRing.lift hi
  letI : Algebra (FractionRing S) ℂ := f.toAlgebra
  letI : IsScalarTower S (FractionRing S) ℂ := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (K := FractionRing S) hi x).symm
  have ht : Transcendental (FractionRing S) z := fun ha =>
    h ((IsFractionRing.isAlgebraic_iff S (FractionRing S) ℂ).mpr ha)
  obtain ⟨σ,hσ⟩ := CM.move_transcendental ht
  exact ⟨σ.restrictScalars S, hσ⟩

theorem fixing_translate {S : Subalgebra k ℂ} {z : ℂ} (h : Transcendental S z) :
    ∃ σ : ℂ ≃ₐ[k] ℂ, (∀ x ∈ S, σ x = x) ∧ σ z = z + 1 := by
  have hi : Function.Injective (algebraMap S ℂ) := fun _ _ e => Subtype.ext e
  obtain ⟨σ,hσ⟩ := translate_aux hi h
  exact ⟨σ.restrictScalars k, fun x hx => σ.commutes ⟨x,hx⟩, hσ⟩

theorem fixing_move {S : Subalgebra k ℂ} {z : ℂ} (h : Transcendental S z) :
    ∃ σ : ℂ ≃ₐ[k] ℂ, (∀ x ∈ S, σ x = x) ∧ σ z ≠ z := by
  obtain ⟨σ,hs,hσ⟩ := fixing_translate h
  exact ⟨σ,hs,by simp [hσ]⟩

theorem fixing_zeta35 (h : Transcendental
    (Algebra.adjoin k {(tau : ℂ), (zetaThree : ℂ), (zetaFive : ℂ)}) (zeta35 : ℂ)) :
    ∃ σ : ℂ ≃ₐ[k] ℂ, σ tau = tau ∧ σ zetaThree = zetaThree ∧
      σ zetaFive = zetaFive ∧ σ zeta35 = (zeta35 : ℂ) + 1 := by
  obtain ⟨σ,hs,hσ⟩ := fixing_translate h
  exact ⟨σ, hs _ (Algebra.subset_adjoin (by simp)), hs _ (Algebra.subset_adjoin (by simp)),
    hs _ (Algebra.subset_adjoin (by simp)), hσ⟩

end PeriodFactor.Numbers
