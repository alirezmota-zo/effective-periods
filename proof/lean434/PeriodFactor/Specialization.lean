import PeriodFactor.Ideal

/-!
# Specialization of a finite tuple on a principal open set

The ideal of relations of a field-valued tuple is prime. By the
Nullstellensatz any polynomial nonzero on this tuple stays nonzero
at some ground-field point satisfying every relation. Applying this
to a product gives the vanishing test on a principal open set.
-/

namespace PeriodFactor.FiniteMotion
open MvPolynomial

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K]

/-- All polynomial relations of b over the ground field hold at q. -/
def Point (b : ι → K) (q : ι → k) : Prop :=
  ∀ p : MvPolynomial ι k, aeval b p = 0 → aeval q p = 0

variable [IsAlgClosed k] [Fintype ι]

theorem exists_point {b : ι → K} (D : MvPolynomial ι k) (hd : aeval b D ≠ 0) :
    ∃ q : ι → k, Point b q ∧ aeval q D ≠ 0 := by
  let J := RingHom.ker (aeval (R := k) b).toRingHom
  haveI : J.IsPrime := RingHom.ker_isPrime _
  have hn : D ∉ vanishingIdeal k (zeroLocus k J) := by
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
    exact hd
  rw [mem_vanishingIdeal_iff] at hn
  push Not at hn
  obtain ⟨q,hq,hdq⟩ := hn
  exact ⟨q,fun p hp => hq p hp,hdq⟩

theorem dense {b : ι → K} (D : MvPolynomial ι k) (hd : aeval b D ≠ 0)
    (p : MvPolynomial ι k)
    (h : ∀ q : ι → k, Point b q → aeval q D ≠ 0 → aeval q p = 0) :
    aeval b p = 0 := by
  by_contra hp
  have hprod : aeval b (D*p) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hd hp
  obtain ⟨q,hq,hn⟩ := exists_point (D*p) hprod
  rw [map_mul] at hn
  exact (right_ne_zero_of_mul hn) (h q hq (left_ne_zero_of_mul hn))

end PeriodFactor.FiniteMotion
