import PeriodFactor.Derivation
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Algebra.Module.Rat

/-!
# Extending a polynomial-valued derivation of the coefficients

The first component of the square-zero extension records the original polynomial.
Its second component therefore differentiates products with the original action,
even when the coefficient derivatives involve the indeterminates.
-/

namespace PeriodFactor.Moving
open MvPolynomial

variable {A σ : Type*} [CommRing A] [Algebra ℚ A]

/-- Extend the derivation on coefficients, holding all polynomial parameters fixed. -/
theorem lift (d : A → MvPolynomial σ A)
    (ha : ∀ a b, d (a+b) = d a + d b)
    (hm : ∀ a b, d (a*b) = C a * d b + d a * C b) :
    ∃ D : Module.End ℚ (MvPolynomial σ A), LocalExp.Leibniz D ∧
      (∀ a, D (C a) = d a) ∧ (∀ i, D (X i) = 0) := by
  let P := MvPolynomial σ A
  have h0 : d 0 = 0 := by simpa using (ha 0 0).symm
  have h1 : d 1 = 0 := by simpa using (hm 1 1).symm
  let F : A →+* TrivSqZeroExt P P := {
    toFun := fun a => (C a, d a)
    map_zero' := TrivSqZeroExt.ext (map_zero C) h0
    map_one' := TrivSqZeroExt.ext (map_one C) h1
    map_add' := fun a b => TrivSqZeroExt.ext (map_add C a b) (ha a b)
    map_mul' := fun a b => TrivSqZeroExt.ext (map_mul C a b) (hm a b) }
  let E : P →+* TrivSqZeroExt P P := eval₂Hom F (fun i => TrivSqZeroExt.inl (X i))
  have ec (a : A) : E (C a) = F a := eval₂Hom_C _ _ _
  have ex (i : σ) : E (X i) = TrivSqZeroExt.inl (X i) := eval₂Hom_X' _ _ _
  have fstE (p : P) : (E p).fst = p := by
    have hid : (TrivSqZeroExt.fstHom P P P).toRingHom.comp E = RingHom.id P := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [RingHom.comp_apply, ec]
        rfl
      · intro i
        rw [RingHom.comp_apply, ex]
        rfl
    exact DFunLike.congr_fun hid p
  let f : P →+ P := {
    toFun := fun p => (E p).snd
    map_zero' := by rw [map_zero]; rfl
    map_add' := by intro a b; rw [map_add]; rfl }
  let D : Module.End ℚ P := { f with map_smul' := map_rat_smul f }
  refine ⟨D, ?_, ?_, ?_⟩
  · intro a b
    change (E (a*b)).snd = a * (E b).snd + (E a).snd * b
    rw [map_mul, TrivSqZeroExt.snd_mul, fstE, fstE]
    rfl
  · intro a
    change (E (C a)).snd = _
    rw [ec]
    rfl
  · intro i
    change (E (X i)).snd = _
    rw [ex]
    rfl

end PeriodFactor.Moving
