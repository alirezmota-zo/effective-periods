import Step
import OddMembers

/-! # Concrete applications of odd-weight Hodge action

The external inputs are stated separately. The step, dual, tensor
closure, genericity and period algebra are upstream definitions.
-/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion
open OAI.NumberTheory.Transcendence (qbar logSpace)
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000

def PolylogSteps (p : RSys.Pred qbar HT) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ z : ℂ,
    HasSum (fun j : ℕ => ((1 : ℂˣ) : ℂ)^j / (j : ℂ)^(d+1)) z ∧
      p (TMatrix.step d z).toSys

variable {p : RSys.Pred qbar HT}

theorem FrameFamily.odd_prime (F : FrameFamily p) (H : PolylogSteps p) (n : ℕ) :
    Prime (oddValue n) := by
  obtain ⟨z,hs,h⟩ := H (2*n+2) (by omega)
  rw [at_one (d := 2*n+2) (by omega) hs] at h
  exact F.step_prime (d := 2*n+2) ⟨n+1,by omega⟩ (odd_ne_zero n) (odd_real n) h

theorem FrameFamily.prime_three_path (F : FrameFamily p) (H : PolylogSteps p) :
    Prime zetaThree := by
  have h : oddValue 0 = zetaThree := by
    apply Subtype.ext
    change riemannZeta ((2*0+3:ℕ):ℂ) = riemannZeta 3
    norm_num
  exact h ▸ F.odd_prime H 0

theorem FrameFamily.prime_five_path (F : FrameFamily p) (H : PolylogSteps p) :
    Prime zetaFive := by
  have h : oddValue 1 = zetaFive := by
    apply Subtype.ext
    change riemannZeta ((2*1+3:ℕ):ℂ) = (zetaFive:ℂ)
    rw [coe_zetaFive]
    norm_num
  exact h ▸ F.odd_prime H 1

theorem FrameFamily.length_path (F : FrameFamily p) (H : PolylogSteps p) (W : TateWeights) :
    TwentyTwo :=
  twentyTwo_of_degree W.system.toDegree W.system.split_tate (F.prime_three_path H)

/-- A class of frame systems, with the coverage and comparison statements
restricted to those needed to read effective entries. -/
structure Cells (I : Type*) where
  frames : RSys.Pred qbar I
  reverse : ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] (X : RSys qbar I n),
    frames X → ∀ i j, (X.P⁻¹).val i j ∈ AlgebraKZ
  capture : ∀ A : Subalgebra k ℂ,
    (∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] (X : RSys qbar I n),
      frames X → ∀ i j, (X.P⁻¹).val i j ∈ A) → AlgebraKZ ≤ A
  generic : ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] (X : RSys qbar I n),
    frames.Generate X → X.Generic

namespace Cells
theorem family {I : Type*} (D : Cells I) : FrameFamily D.frames.Generate := by
  refine ⟨D.frames.tensorClosed_generate,D.generic,?_⟩
  intro A h
  apply D.capture
  intro n d f X hx
  apply h X (.of hx)
  rintro ⟨i,j⟩
  exact (exact_membership _).mp (D.reverse X hx i j)

theorem primes (D : Cells HT)
    (K : ∀ z ∈ logSpace, D.frames.Generate (kummer z))
    (H : PolylogSteps D.frames.Generate) :
    Prime logTwo ∧ Prime zetaThree ∧ Prime zetaFive ∧
    (∀ n : ℕ, Prime (oddValue n)) ∧
    ∀ (x : ℝ) (hx : IsAlgebraic ℚ x) (hp : 0 < x), x ≠ 1 →
      Prime (⟨(Real.log x : ℂ),real_log_mem hx hp⟩ : P) :=
  ⟨D.family.log_two K,D.family.prime_three_path H,D.family.prime_five_path H,
    D.family.odd_prime H,fun _ hx hp hu => D.family.real_logs K hx hp hu⟩

end Cells
end NumericalBridge
#check NumericalBridge.sign_move
#check NumericalBridge.FrameFamily.step_prime
#check NumericalBridge.FrameFamily.length_path
#print NumericalBridge.Cells
#print NumericalBridge.PolylogSteps
#check NumericalBridge.Cells.primes
#print axioms NumericalBridge.Cells.primes
#print axioms NumericalBridge.FrameFamily.length_path
