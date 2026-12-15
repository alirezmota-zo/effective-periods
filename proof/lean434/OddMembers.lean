import FamilyTest

/-! # Odd values from unit-root path systems

This file uses only the numerical shape of the depth-one path systems
and the series at the root of unity 1. The systems are hypotheses.
-/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers Matrix ComplexConjugate
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman (PiOddIndependent)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

variable {I : Type*} {p : RSys.Pred qbar I}

def oddValue (n : ℕ) : P :=
  ⟨riemannZeta ((2*n+3:ℕ) : ℂ),zeta_mem (by omega)⟩

def PathSteps (p : RSys.Pred qbar I) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ z : ℂ,
    HasSum (fun j : ℕ => ((1 : ℂˣ) : ℂ)^j / (j : ℂ)^(d+1)) z ∧
    ∃ Y : RSys qbar I (Fin 2), p Y ∧ Y.P.val = !![(tau:ℂ)^(d+1), z; 0, 1]

theorem at_one {d : ℕ} (hd : 0 < d) {z : ℂ}
    (hs : HasSum (fun j : ℕ => ((1 : ℂˣ) : ℂ)^j / (j : ℂ)^(d+1)) z) :
    z = riemannZeta ((d+1 : ℕ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one (by omega)]
  simpa only [Units.val_one,one_pow] using hs.tsum_eq.symm

theorem odd_real (n : ℕ) : conj (oddValue n : ℂ) = (oddValue n : ℂ) := by
  change conj (riemannZeta ((2*n+3 : ℕ) : ℂ)) = _
  rw [zeta_cube (by omega), Complex.conj_ofReal]
  exact (zeta_cube (by omega : 1 < 2*n+3)).symm

theorem odd_ne_zero (n : ℕ) : (oddValue n : ℂ) ≠ 0 := by
  have hn : 1 < 2*n+3 := by omega
  change riemannZeta ((2*n+3 : ℕ) : ℂ) ≠ 0
  rw [zeta_cube hn,zeta_cube_integral hn]
  have hs : Summable (fun j : ℕ => 1 / (j + 1 : ℝ) ^ (2*n+3)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hn)
  exact Complex.ofReal_ne_zero.mpr
    (hs.tsum_pos (fun j => by positivity) 0 (by norm_num)).ne'

theorem odd_imag (n : ℕ) : conj ((tau^(2*n+3) : P) : ℂ) = -((tau^(2*n+3) : P) : ℂ) := by
  have et : conj (tau : ℂ) = -(tau : ℂ) := by
    simp only [coe_tau,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  have eo : Odd (2*n+3) := ⟨n+1,by omega⟩
  change conj ((tau:ℂ)^(2*n+3)) = -((tau:ℂ)^(2*n+3))
  rw [map_pow,et,eo.neg_pow]

theorem odd_trans (H : PiOddIndependent) (n : ℕ) :
    Transcendental ℚ (oddValue n : ℂ) := by
  have h : Transcendental qbar (riemannZeta (2 * (n : ℂ) + 3)) :=
    H.transcendental (some n)
  change Transcendental ℚ (riemannZeta ((2*n+3 : ℕ) : ℂ))
  push_cast
  exact h.restrictScalars (algebraMap ℚ qbar).injective

namespace FrameFamily
variable (F : FrameFamily p)
include F

theorem odd_member (steps : PathSteps p) (n : ℕ) :
    Member p !![((tau^(2*n+3) : P) : ℂ),0;(oddValue n : ℂ),1] := by
  obtain ⟨z,hs,Y,hY,e⟩ := steps (2*n+2) (by omega)
  rw [at_one (by omega) hs] at e
  refine ⟨Y.dual,F.closed.dual hY,?_⟩
  change Y.P.valᵀ = _
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem all_odd (steps : PathSteps p) (H : PiOddIndependent) (n : ℕ) :
    Prime (oddValue n) := by
  obtain ⟨D,R⟩ := F.pair (t := tau^(2*n+3)) (y := oddValue n) (F.odd_member steps n)
  exact (D.prime_iff R (pow_ne_zero _ tau_cne) (odd_imag n) (odd_real n)).mpr (odd_trans H n)
end FrameFamily
end NumericalBridge
#check NumericalBridge.FrameFamily.all_odd
#print axioms NumericalBridge.FrameFamily.all_odd
