import PeriodFactor.HarmonicDouble
import Mathlib.NumberTheory.ZetaValues

/-! The Basel sum in the period normalization τ = 2πi. -/

noncomputable section
namespace PeriodFactor.Harmonic

theorem Z_basel : (Z [2] : ℂ) = -(Numbers.tau : ℂ)^2 / 24 := by
  have h : Z [2] = Real.pi ^ 2 / 6 :=
    (tsum_congr (A_single (a := 2) (by decide))).trans hasSum_zeta_two.tsum_eq
  rw [h, Numbers.coe_tau, Complex.ofReal_div, Complex.ofReal_pow,
    mul_pow (2 * (Real.pi : ℂ)) Complex.I, Complex.I_sq]
  push_cast
  ring

end PeriodFactor.Harmonic
