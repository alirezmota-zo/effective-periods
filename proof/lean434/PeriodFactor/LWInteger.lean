import PeriodFactor.GaloisSeparation
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Integral values in exponential independence arguments

An algebraic integer fixed by all rational automorphisms is an ordinary
integer. A power of a common denominator clears an integral polynomial
evaluation, even when the supplied degree bound is not sharp.
-/

noncomputable section
namespace PeriodFactor.Numbers.LW
open Polynomial

theorem fixed_integer {z : ℂ} (h : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ z = z)
    (hi : IsIntegral ℤ z) : ∃ n : ℤ, (n : ℂ) = z := by
  obtain ⟨q, rfl⟩ := rational_of_aut_fixed h
  have hq : IsIntegral ℤ q := isIntegral_algebraMap_iff.mp hi
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hq
  exact ⟨n, by simp⟩

theorem int_scaled_eval (g : ℤ[X]) (k : ℤ) (z : ℂ) (t : ℕ) (ht : g.natDegree ≤ t)
    (h : IsIntegral ℤ ((k : ℂ) * z)) :
    IsIntegral ℤ ((k : ℂ)^t * aeval z g) := by
  rw [aeval_eq_sum_range, Finset.mul_sum]
  refine IsIntegral.sum _ fun i hi => ?_
  have hit := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) ht
  have hk : IsIntegral ℤ (k : ℂ) := isIntegral_algebraMap (x := k)
  have hc : IsIntegral ℤ (algebraMap ℤ ℂ (g.coeff i)) := isIntegral_algebraMap
  rw [Algebra.smul_def]
  convert (hc.mul (hk.pow (t - i))).mul (h.pow i) using 1
  rw [mul_pow, mul_assoc _ ((k : ℂ) ^ (t-i)), ← mul_assoc ((k : ℂ) ^ (t-i)), ← pow_add,
    Nat.sub_add_cancel hit]
  ring

end PeriodFactor.Numbers.LW
