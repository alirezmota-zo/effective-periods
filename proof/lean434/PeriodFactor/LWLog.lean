import PeriodFactor.LWSubsets
import PeriodFactor.LWInteger
import PeriodFactor.LWEstimate
import PeriodFactor.MinimalPair

/-!
# Transcendence of log 2 and the local primality criterion

Only the last theorem invokes period orbit hypotheses.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Polynomial Finset
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
namespace LW
theorem half_exp_transcendental {z : ℂ} (h : 2 * Complex.exp z = 1) :
    Transcendental ℚ z := by
  rintro ⟨p,hp,he⟩
  have hz : z ∈ roots p := by
    rw [roots,Multiset.mem_toFinset,mem_aroots]
    exact ⟨hp,he⟩
  obtain ⟨w,hw,eq⟩ := equation p hz h
  obtain ⟨P,hP,hroots⟩ := arg_polynomial p
  obtain ⟨k,hk,int⟩ := arg_denominator p
  apply no_relation (nz p) w hw coeff arg eq P hP hroots k hk
  intro g t ht
  apply fixed_integer
  · intro σ
    rw [map_mul,map_pow,map_intCast,fixed_sum p g σ]
  · rw [Finset.mul_sum]
    refine IsIntegral.sum _ fun s hs => ?_
    rw [mul_left_comm]
    exact (show IsIntegral ℤ (coeff s : ℂ) from isIntegral_algebraMap (x := coeff s)).mul
      (int_scaled_eval g k (arg s) t ht (int s hs))
end LW

theorem logTwo_transcendental : Transcendental ℚ (logTwo : ℂ) := by
  intro h
  have he : Complex.exp (logTwo : ℂ) = 2 := by
    rw [coe_logTwo,Complex.exp_log (by norm_num)]
  exact LW.half_exp_transcendental (z := -(logTwo : ℂ)) (by
    rw [Complex.exp_neg,he]; norm_num) h.neg

theorem real_log_two_transcendental : Transcendental ℚ (Real.log 2 : ℂ) := by
  have e : (logTwo : ℂ) = (Real.log 2 : ℝ) := by
    rw [coe_logTwo,Complex.ofReal_log (by norm_num),Complex.ofReal_ofNat]
  rw [← e]
  exact logTwo_transcendental

theorem log_two_real : Transcendental ℚ (Real.log 2) :=
  fun h => real_log_two_transcendental (h.algebraMap (A := ℂ))

theorem logTwo_prime_real (D : PairCover tau logTwo) (R : HasRealPair tau logTwo) :
    Prime logTwo :=
  (logTwo_prime_iff D R).mpr real_log_two_transcendental

end PeriodFactor.Numbers
