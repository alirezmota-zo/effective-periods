import DualFrames

/-! # The linked quotient is forced by the weight-eight path -/
noncomputable section
namespace NumericalBridge.Graded
open PeriodFactor.Numbers OddReflection Matrix
open OAI.NumberTheory.Transcendence (qbar tatePeriod)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.MixedTate
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
variable {p : RSys.Pred qbar HT} {n : ℕ}

private def J (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i.rev = j then 1 else 0

private theorem JJ : J n * J n = 1 := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i.rev (Finset.mem_univ _)]
  · simp [J,Matrix.one_apply]
  intro b _ hb
  simp [J,Ne.symm hb]

private def R (n : ℕ) : GL (Fin n) ℂ := ⟨J n,J n,JJ,JJ⟩

private theorem rev_val (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ((R n).val * X * ((R n)⁻¹).val) i j = X i.rev j.rev := by
  have hj (k : Fin n) : k.rev = j ↔ k = j.rev := by
    constructor
    · intro e; rw [← e]; simp
    intro e; rw [e]; simp
  simp [R,J,Matrix.mul_apply,hj]

def reversed {w : Fin n → ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (D : Graded p w B) (cl : p.TensorClosed) (v : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hw : ∀ i, w i.rev = v i) (he : ∀ i j, B i.rev j.rev = A i j) : Graded p v A := by
  refine D.change cl (R n) (fun σ => ?_) A v
    (Matrix.ext fun i j => (rev_val _ _ _).trans (he i j)) (fun t => ?_)
  · ext i j
    simp [R,J,apply_ite]
  ext i j
  rw [rev_val]
  by_cases h : i = j
  · subst j; simp [hw]
  have h' : i.rev ≠ j.rev := fun e => h (by simpa using congrArg Fin.rev e)
  simp [h,h']

def log_frame (cl : p.TensorClosed) (x : ℂ) (h : p (TMatrix.step 0 x).toSys) :
    Graded p w₂ (MixedOrbit.D w₂ * N₂ x) := by
  let Y := dual cl _ h ![1,0] (by intro i; fin_cases i <;> rfl)
  refine Y.reversed cl _ _ (by intro i; fin_cases i <;> rfl) ?_
  intro i j
  rw [TMatrix.step_P]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.rev, MixedOrbit.D, w₂,N₂,diagonal_mul,show tatePeriod = (tau:ℂ) from rfl]

def linked (F : FrameFamily p) (h : p (Depth.Ordinary.adapted 8).toSys) :
    Graded p w zetaB := by
  have hg := Depth.Ordinary.adapted_triangle h F
  let Y := dual F.closed _ hg ![8,3,0] (by intro i; fin_cases i <;> rfl)
  refine Y.reversed F.closed _ _ (by intro i; fin_cases i <;> rfl) ?_
  intro i j
  change Depth.upper j.rev i.rev = _
  fin_cases i <;> fin_cases j <;>
    simp [Fin.rev,Depth.upper,zetaB,period,w,N,diagonal_mul,cornerEight_val]

open Depth.Ordinary
open OAI.NumberTheory.Transcendence.Curves
def signed (cl : p.TensorClosed) (h : p (adapted n).toSys) :
    Graded p deg (MixedOrbit.D deg * signedN n) := by
  let X := dual cl _ h deg (fun _ => rfl)
  let U : Matrix (Word Bool n) (Word Bool n) ℂ := diagonal sign
  have hu : U * U = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [U,sign_sq]
    simp [U,h]
  let Q : GL (Word Bool n) ℂ := ⟨U,U,hu,hu⟩
  refine X.change cl Q (fun σ => ?_) _ deg (signed_conjugation n).symm (fun t => ?_)
  · change U.map σ = U
    rw [show U = diagonal sign from rfl,diagonal_map (map_zero _)]
    simp [sign]
  ext i j
  change (U * diagonal (fun j : Word Bool n => (t:ℂ)^deg j) * U) i j = _
  unfold U
  by_cases e : i = j
  · subst j
    simp [mul_diagonal, mul_right_comm _ _ (sign i), sign_sq]
  simp [mul_diagonal,e]

end NumericalBridge.Graded
#print axioms NumericalBridge.Graded.linked
#print axioms NumericalBridge.Graded.signed
