import RowDerivative
import MatrixDetection
import RawMatrix

/-! # Recovering mixed-period responses from the empty-word row -/
noncomputable section
namespace PeriodFactor.Numbers
open Moving Polynomial Matrix
open NumericalBridge.EulerGap
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {G U : Grading k P} {F : P →ₐ[k] P}
    {r : ι → P} {w : ι → ℕ} {o : ι}

structure BasedRow (G : Grading k P) (r : ι → P) (w : ι → ℕ) (o : ι) : Prop where
  zero : w o = 0
  first : r o = 1
  others : ∀ l, w l = 0 → l ≠ o → r l = 0
  grade : ∀ l, G.H (r l) = monomial (w l) (r l)

namespace BasedRow
variable (B : BasedRow G r w o)

include B in
omit [Fintype ι] in
theorem constant (l : ι) : (G.H (r l)).coeff 0 = if l = o then 1 else 0 := by
  rw [B.grade,coeff_monomial]
  by_cases h : l = o
  · subst l
    simp [B.zero,B.first]
  · by_cases e : w l = 0
    · simp [e,B.others l e h,h]
    · simp [e,h]

include B in
theorem project (a : ι → k) :
    (G.H (∑ l, a l • r l)).coeff 0 = algebraMap k P (a o) := by
  rw [map_sum,finset_sum_coeff]
  simp only [map_smul,coeff_smul,B.constant]
  simp [Algebra.smul_def]

include B in
omit [DecidableEq ι] in
theorem stable {big : Bool} (h : ∀ l, (r l:ℂ) ∈ baseAlg big)
    (a : ι → k) (m : ℕ) :
    (((G.H (∑ l, a l • r l)).coeff m : P):ℂ) ∈ baseAlg big := by
  rw [map_sum,finset_sum_coeff]
  change P.val (∑ l, (G.H (a l • r l)).coeff m) ∈ _
  rw [map_sum]
  apply Subalgebra.sum_mem
  intro l _
  rw [map_smul,B.grade,coeff_smul,coeff_monomial]
  split
  · rw [map_smul]
    exact (baseAlg big).smul_mem (h l) _
  · simp

include B in
theorem read (q v : Matrix ι ι k) (hf : ∀ a, (U.H a).eval 2 = F a)
    (hq : q*v=1) (hv : v*q=1)
    (hr : ∀ j, F (r j) = ∑ l, (q * diagonal (fun a => (2:k)^w a) * v) l j • r l)
    (j : ι) (hp : 0 < w j) :
    G.part (w j) (Grading.tangent U.H) (r j) =
      algebraMap k P (response w q v o j) := by
  have hne : o ≠ j := fun e => by rw [← e,B.zero] at hp; exact (lt_irrefl _ hp)
  rw [G.part_at _ _ (B.grade j),if_pos le_rfl,Nat.sub_self,
    U.row_tangent hf r q v w hq hv hr,B.project]
  simp [response,euler,hne]

include B in
theorem invariant {big : Bool} (h : ∀ l, (r l:ℂ) ∈ baseAlg big)
    (q v : Matrix ι ι k) (hf : ∀ a, (U.H a).eval 2 = F a)
    (hq : q*v=1) (hv : v*q=1)
    (hr : ∀ j, F (r j) = ∑ l, (q * diagonal (fun a => (2:k)^w a) * v) l j • r l)
    (j : ι) (n : ℕ) :
    ((G.part n (Grading.tangent U.H) (r j) : P):ℂ) ∈ baseAlg big := by
  rw [G.part_at _ _ (B.grade j),U.row_tangent hf r q v w hq hv hr]
  split
  · exact B.stable h _ _
  · exact (baseAlg big).zero_mem
end BasedRow
end PeriodFactor.Numbers
#print axioms PeriodFactor.Numbers.BasedRow.read
