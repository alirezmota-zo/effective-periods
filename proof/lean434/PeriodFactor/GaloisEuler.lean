import PeriodFactor.GaloisDescent
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The infinitesimal CM test

A pair of first derivatives at the identity detects the sum of the two
weights on a common eigenvector. Requiring equal sums for each conjugate
pairing, and arbitrary finite dependence, is equivalent to admissibility
and balance of the label. The constants for the different conjugates
need not be given in advance.
-/

noncomputable section
namespace PeriodFactor.Numbers.Galois
open Polynomial

variable {D : Type*} [CommRing D]

def EulerPairs (T : Γ → P →+* Polynomial D) (a : P) : Prop :=
  ∀ g h l : AutK,
    (derivative (T (embed (g*h)) a)).eval 1 +
      (derivative (T (embed (g*conjK*h)) a)).eval 1 =
    (derivative (T (embed (g*l)) a)).eval 1 +
      (derivative (T (embed (g*conjK*l)) a)).eval 1

variable {T : Γ → P →+* Polynomial D} {j : P →+* D} {a : P} {n : Γ → ℕ}

theorem euler_sum (he : ∀ γ, T γ a = monomial (n γ) (j a)) (γ δ : Γ) :
    (derivative (T γ a)).eval 1 + (derivative (T δ a)).eval 1 =
      j a * ↑(n γ + n δ) := by
  simp only [he,derivative_monomial,eval_monomial,one_pow,mul_one,← mul_add,← Nat.cast_add]

theorem euler_of_ok_weight {w : ℕ} (he : ∀ γ, T γ a = monomial (n γ) (j a))
    (ho : ok n) (hw : CM.Weight c w n) : EulerPairs T a := by
  intro g h l
  have hu := ((ok_weight_iff_uniform n w).mp ⟨ho,hw⟩).2
  rw [euler_sum he,euler_sum he,hu,hu]

variable [IsDomain D] [CharZero D]

theorem allPairs_of_euler (hj : Function.Injective j) (ha : a ≠ 0)
    (he : ∀ γ, T γ a = monomial (n γ) (j a)) (hp : EulerPairs T a) : AllPairs n := by
  intro g
  refine ⟨n (embed (g*1)) + n (embed (g*conjK*1)),fun h => ?_⟩
  have e := hp g h 1
  rw [euler_sum he,euler_sum he] at e
  exact Nat.cast_injective (R := D) (mul_left_cancel₀ ((map_ne_zero_iff _ hj).mpr ha) e)

/-- A CM label from an arbitrary finite family of algebraic tests and
paired first derivatives on one eigenvector. -/
theorem ok_weight_of_euler (hj : Function.Injective j) (ha : a ≠ 0)
    (he : ∀ γ, T γ a = monomial (n γ) (j a)) (hf : FiniteInputs n)
    (hp : EulerPairs T a) : ok n ∧ ∃ w, CM.Weight c w n :=
  (ok_weight_iff_allPairs n).mpr ⟨hf,allPairs_of_euler hj ha he hp⟩

theorem ok_weight_iff_euler (hj : Function.Injective j) (ha : a ≠ 0)
    (he : ∀ γ, T γ a = monomial (n γ) (j a)) :
    (ok n ∧ ∃ w, CM.Weight c w n) ↔ FiniteInputs n ∧ EulerPairs T a := by
  constructor
  · rintro ⟨ho,w,hw⟩
    exact ⟨((ok_weight_iff_uniform n w).mp ⟨ho,hw⟩).1,euler_of_ok_weight he ho hw⟩
  · rintro ⟨hf,hp⟩
    exact ok_weight_of_euler hj ha he hf hp

end PeriodFactor.Numbers.Galois
