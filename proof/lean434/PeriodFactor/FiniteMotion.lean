import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Matrix.Mul

/-!
# Polynomial relations along a finite linear motion

A single matrix preserving all relations of a tuple also preserves them on
iteration. A polynomial observable that increases by one at the first step
increases by one at every step, even when the tuple has algebraic relations.
-/

noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial

variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] [Fintype ι]

def move (b : ι → A) (M : Matrix ι ι k) (i : ι) : A :=
  ∑ j, b j * algebraMap k A (M j i)

def Preserves (b : ι → A) (M : Matrix ι ι k) : Prop :=
  ∀ p : MvPolynomial ι k, aeval b p = 0 → aeval (move b M) p = 0

theorem move_one (k : Type*) [Field k] {A ι : Type*} [CommRing A] [Algebra k A]
    [Fintype ι] [DecidableEq ι] (b : ι → A) : move b (1 : Matrix ι ι k) = b := by
  funext i
  simp [move,Matrix.one_apply]

theorem move_mul (b : ι → A) (M N : Matrix ι ι k) :
    move b (M * N) = move (move b M) N := by
  funext i
  simp only [move,Matrix.mul_apply,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem eval_move (b : ι → A) (M : Matrix ι ι k) (p : MvPolynomial ι k) :
    aeval b (aeval (move (X : ι → MvPolynomial ι k) M) p) = aeval (move b M) p := by
  rw [comp_aeval_apply]
  simp only [move,map_sum,map_mul,aeval_X,AlgHom.commutes]
  rfl

theorem preserves_mul {b : ι → A} {M N : Matrix ι ι k}
    (hM : Preserves b M) (hN : Preserves b N) : Preserves b (M*N) := by
  intro p hp
  rw [move_mul,← eval_move]
  apply hM
  rw [eval_move]
  exact hN p hp

variable [DecidableEq ι]

theorem iterate {b : ι → A} {M : Matrix ι ι k} (h : Preserves b M) (n : ℕ) :
    Preserves b (M ^ n) := by
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero,move_one]
    exact hp
  | succ n ih =>
    rw [pow_succ]
    exact preserves_mul ih h

theorem drift {b : ι → A} {M : Matrix ι ι k} (h : Preserves b M) (p : MvPolynomial ι k)
    (hp : aeval (move b M) p = aeval b p + 1) (n : ℕ) :
    aeval (move b (M ^ n)) p = aeval b p + (n : A) := by
  induction n with
  | zero => rw [pow_zero,move_one,Nat.cast_zero,add_zero]
  | succ n ih =>
    let q := aeval (move (X : ι → MvPolynomial ι k) M) p - (p + 1)
    have hq : aeval b q = 0 := by
      unfold q
      rw [map_sub,eval_move,map_add,map_one,hp,sub_self]
    have he := iterate h n q hq
    unfold q at he
    rw [map_sub,eval_move,map_add,map_one,sub_eq_zero,ih] at he
    rw [pow_succ,move_mul,he,Nat.cast_succ,add_assoc]

end PeriodFactor.FiniteMotion
