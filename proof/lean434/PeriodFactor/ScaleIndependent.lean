import PeriodFactor.ScaleOrbit
import PeriodFactor.Primitive
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Independence of the distinguished coordinate from finite scaling

A single scaling curve sends the distinguished element to a polynomial
of degree one, ruling out any algebraic relation over the scalar field.
The polynomial splitting then gives independence of all coordinates.
-/

namespace PeriodFactor.Curve
open MvPolynomial
variable {k A σ : Type*} [Field k] [CommRing A] [IsDomain A] [CharZero A]
    [Algebra k A] {τ : A} {y : σ → A}

theorem scale_transcendental (h0 : τ ≠ 0) (M : FiniteMotion.Scales k τ) :
    Transcendental k τ := by
  obtain ⟨R,ht,H,_,_,hT⟩ := M.curves ∅
  have hX : Transcendental A (Polynomial.C τ * Polynomial.X) := by
    apply Polynomial.transcendental
    · rw [Polynomial.natDegree_C_mul_X _ h0]
      exact one_ne_zero
    · rw [Polynomial.leadingCoeff_C_mul_X]
      exact mem_nonZeroDivisors_of_ne_zero h0
  intro h
  have hr : IsAlgebraic k (⟨τ,ht⟩ : R) := Subalgebra.isAlgebraic_iff_isAlgebraic_val.mpr h
  have he := hr.algHom H
  rw [hT] at he
  exact (hX.restrictScalars (algebraMap k A).injective) he

theorem scale_independent (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) (h0 : τ ≠ 0) (M : FiniteMotion.Scales k τ) :
    Function.Injective (present k τ y) := by
  let t : T.coeffs hs := ⟨τ,T.mem_base_of_fixed ht⟩
  have h : Transcendental k t := fun ha =>
    scale_transcendental h0 M (Subalgebra.isAlgebraic_iff_isAlgebraic_val.mp ha)
  intro p q hpq
  have he := congrArg (T.algSplit hs).symm hpq
  rw [Detection.presentation_compat T hs ht, Detection.presentation_compat T hs ht] at he
  exact (optionEquivRight k σ).injective
    (MvPolynomial.map_injective (Polynomial.aeval (R := k) t).toRingHom
      (transcendental_iff_injective.mp h) he)

end PeriodFactor.Curve
