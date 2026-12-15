import PeriodFactor.Stages
import PeriodFactor.MotionInverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# A central translation from two noncommuting motions

The three observations are ordered (single zeta, double zeta, logarithm).
The third motion fixes the two zeta coordinates. A shear in the middle
coordinate and a shift in the first give the missing central direction.
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]
    [Fintype ι] [DecidableEq ι] {b : ι → A} {M N : Matrix ι ι k}

def Shears (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]
    (y : Fin 3 → A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b : ι → A)
    (p : Fin 3 → MvPolynomial ι k) (M N K : Matrix ι ι k),
    Function.Surjective (aeval b : MvPolynomial ι k → A) ∧
    (∀ j, aeval b (p j) = y j) ∧
    IsUnit M ∧ Preserves b M ∧ IsUnit N ∧ Preserves b N ∧ IsUnit K ∧ Preserves b K ∧
    (∀ j, aeval (move b M) (p j) = y j + if j = 0 then 1 else 0) ∧
    (∀ j, aeval (move b N) (p j) = y j + if j = 1 then y 0 else 0) ∧
    (∀ j, aeval (move b K) (p j) = y j + if j = 2 then 1 else 0)

omit [DecidableEq ι] in
theorem compose_value (h : Preserves b M) {p q : MvPolynomial ι k}
    (e : aeval (move b N) p = aeval b q) :
    aeval (move b (M*N)) p = aeval (move b M) q := by
  have step := h (aeval (move X N) p - q) (by rw [map_sub,eval_move,e,sub_self])
  rwa [map_sub,eval_move,← move_mul,sub_eq_zero] at step

variable [IsAlgClosed k] [CharZero k] [IsDomain A] [CharZero A]

theorem inverse (hu : IsUnit M) (h : Preserves b M) : Preserves b M⁻¹ := by
  intro p hp
  rw [← eval_move]
  apply reflect hu h
  rw [eval_move,← move_mul,Matrix.mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp hu),
    move_one,hp]

theorem quotient_shift (hu : IsUnit N) (h : Preserves b N) (p : MvPolynomial ι k)
    (d : k) (e : aeval (move b M) p = aeval (move b N) p + algebraMap k A d) :
    aeval (move b (N⁻¹*M)) p = aeval b p + algebraMap k A d := by
  have u := compose_value (inverse hu h) (p := p) (N := M)
    (q := aeval (move X N) p + C d)
    (by rw [map_add,eval_move,aeval_C,e])
  rw [u,map_add,eval_move,← move_mul,Matrix.nonsing_inv_mul _ (N.isUnit_iff_isUnit_det.mp hu),
    move_one,aeval_C]

theorem Shears.stage {y : Fin 3 → A} (H : Shears k y) : Stage k y := by
  obtain ⟨ι,fi,di,b,p,M,N,K,hb,hp,hm,hM,hn,hN,hk,hK,eM,eN,eK⟩ := H
  refine ⟨ι,fi,di,b,p,hb,hp,fun i => ?_⟩
  fin_cases i
  · exact ⟨M,hm,hM,eM⟩
  · have hnm := hn.mul hm
    have hNM := preserves_mul hN hM
    refine ⟨(N*M)⁻¹*(M*N),(Matrix.isUnit_nonsing_inv_iff.mpr hnm).mul (hm.mul hn),
      preserves_mul (inverse hnm hNM) (preserves_mul hM hN), fun j => ?_⟩
    have a := compose_value hM (N := N) (p := p j)
      (q := p j + if j = 1 then p 0 else 0)
      (by rw [eN,map_add,hp]; split <;> simp [hp])
    have c := compose_value hN (N := M) (p := p j)
      (q := p j + if j = 0 then 1 else 0)
      (by rw [eM,map_add,hp]; split <;> simp)
    have cross : aeval (move b (M*N)) (p j) = aeval (move b (N*M)) (p j) +
        algebraMap k A (if j = 1 then 1 else 0) := by
      rw [a,c,map_add,map_add]
      fin_cases j <;> simp [eM,eN,add_assoc]
    have s := quotient_shift hnm hNM (p j) _ cross
    simpa [hp,apply_ite (algebraMap k A)] using s
  · exact ⟨K,hk,hK,eK⟩

end PeriodFactor.FiniteMotion

