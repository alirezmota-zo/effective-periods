/-
Copyright (c) 2022 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao

Modified for Lean 4.28. Adapted from the analytic conclusion of the
Lindemann-Weierstrass proof in Mathlib, specialized to a finite integer
relation with an explicit integrality hypothesis.
Source: leanprover-community/mathlib4, d61feb76bb9a4990d4d8d068356951fb2b62c9ac
Mathlib/NumberTheory/Transcendental/Lindemann/Basic.lean
SHA-256 17c7318f3f98a8af646fbd5dc9616f894e3f9e7d5fb671c94ca4ba6ad0390f44
-/
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Topology.Algebra.Order.Floor

/-! # The analytic contradiction for an integer exponential relation -/
namespace PeriodFactor.Numbers.LW
open Polynomial Finset
open scoped Nat

theorem no_relation {ι : Type} (s : Finset ι) (w : ℤ) (hw : w ≠ 0) (d : ι → ℤ) (u : ι → ℂ)
    (he : (w:ℂ) + ∑ i ∈ s, (d i:ℂ) * Complex.exp (u i) = 0) (P : ℤ[X])
    (hP : P.eval 0 ≠ 0) (roots : ∀ i ∈ s, u i ∈ P.aroots ℂ) (k : ℤ) (hk : k ≠ 0)
    (int : ∀ (g : ℤ[X]) (t : ℕ), g.natDegree ≤ t →
      ∃ z : ℤ, (z:ℂ) = (k:ℂ)^t * ∑ i ∈ s, (d i:ℂ) * g.aeval (u i)) : False := by
  obtain ⟨c, hc'⟩ := LindemannWeierstrass.exp_polynomial_approx P hP
  let L := ∑ i ∈ s, ‖(d i : ℂ)‖
  let N := max (P.eval 0).natAbs (max k.natAbs w.natAbs)
  obtain ⟨q, hqN, prime_q, hq⟩ : ∃ q : ℕ, N < q ∧ Nat.Prime q ∧
      L * (‖(k : ℂ)‖ ^ P.natDegree * c) ^ q / (q - 1)! < 1 := by
    have (x : ℝ) : Filter.Tendsto (fun n ↦ x ^ n / (n - 1)!) .atTop (nhds 0) := by
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      simpa [pow_succ', mul_div_assoc] using
        (FloorSemiring.tendsto_pow_div_factorial_atTop x).const_mul x
    simpa only [Nat.succ_le_iff, mul_div_assoc] using
      Filter.Frequently.forall_exists_of_atTop
        ((Filter.frequently_atTop.mpr Nat.exists_infinite_primes).and_eventually <|
          Filter.Tendsto.eventually_lt_const (u := 1) (by simp)
            ((this (‖(k : ℂ)‖ ^ P.natDegree * c)).const_mul L))
        (N + 1)
  obtain ⟨hPq,hkq,hwq⟩ := (show (P.eval 0).natAbs < q ∧ k.natAbs < q ∧ w.natAbs < q by
    simpa only [N,max_lt_iff] using hqN)
  obtain ⟨n, hn, g, hg, hc⟩ := hc' q hPq prime_q
  let t := P.natDegree * q
  have ht : g.natDegree ≤ t := by
    dsimp only [t]
    rw [mul_comm]
    exact hg.trans tsub_le_self
  obtain ⟨z,hz⟩ := int g t ht
  let E (i : ι) := (q : ℂ) * g.aeval (u i) - (n : ℂ) * Complex.exp (u i)
  have bound (i : ι) (hi : i ∈ s) : ‖E i‖ ≤ c^q / (q - 1)! := by
    dsimp only [E]
    rw [norm_sub_rev]
    simpa only [zsmul_eq_mul,nsmul_eq_mul] using hc (roots i hi)
  have hsum : ∑ i ∈ s, (d i : ℂ) * E i =
      (q : ℂ) * ∑ i ∈ s, (d i : ℂ) * g.aeval (u i) -
      (n : ℂ) * ∑ i ∈ s, (d i : ℂ) * Complex.exp (u i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold E; ring
  have eq : ((k ^ t * n * w + q * z : ℤ) : ℂ) =
      (k : ℂ) ^ t * ∑ i ∈ s, (d i : ℂ) * E i := by
    push_cast
    rw [hsum,hz,eq_neg_of_add_eq_zero_left he]
    ring
  have small : ‖((k ^ t * n * w + q * z : ℤ) : ℂ)‖ < 1 := by
    rw [eq,norm_mul,norm_pow]
    calc
      _ ≤ ‖(k : ℂ)‖ ^ t * ∑ i ∈ s, ‖(d i : ℂ) * E i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ‖(k : ℂ)‖ ^ t * ∑ i ∈ s, ‖(d i : ℂ)‖ * (c^q / (q-1)!) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (bound i hi) (norm_nonneg _)
      _ = L * (‖(k : ℂ)‖ ^ P.natDegree * c) ^ q / (q - 1)! := by
        rw [← Finset.sum_mul,mul_pow]
        dsimp only [L,t]
        rw [pow_mul]
        ring
      _ < 1 := hq
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt,
    Int.abs_lt_one_iff] at small
  have hd : q ∣ (k ^ t * n * w).natAbs := by
    rw [← Int.ofNat_dvd_left, ← Int.dvd_add_self_mul, small]
    exact dvd_zero _
  simp_rw [Int.natAbs_mul, prime_q.dvd_mul, Int.natAbs_pow] at hd
  obtain (h | h) | h := hd
  · exact hkq.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hk) (prime_q.dvd_of_dvd_pow h))
  · exact hn (Int.ofNat_dvd_left.mpr h)
  · exact hwq.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hw) h)

end PeriodFactor.Numbers.LW
