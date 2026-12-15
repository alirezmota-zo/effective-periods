import PeriodFactor.FiniteMotion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Right multiplication as a linear motion

Right multiplication on matrix entries acts by the same invertible matrix
on each row. Two specified rows of a second matrix determine the corresponding
entries of the product with its inverse, without conditions on other rows.
-/

namespace PeriodFactor.FiniteMotion
open scoped Kronecker
noncomputable section

variable {k K ι : Type*}

/-- Index matrix entries by pairs without choosing an enumeration. -/
def flat (B : Matrix ι ι K) (ij : ι × ι) := B ij.1 ij.2

variable [Field k] [Field K] [Algebra k K] [Fintype ι] [DecidableEq ι]

theorem right_matrix (B : Matrix ι ι K) (M : Matrix ι ι k) (hM : IsUnit M) :
    ∃ L : Matrix (ι × ι) (ι × ι) k,
      IsUnit L ∧ move (flat B) L = flat (B * M.map (algebraMap k K)) := by
  refine ⟨(1 : Matrix ι ι k) ⊗ₖ M,?_,?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_kronecker,Matrix.det_one,one_pow,one_mul]
    exact (M.isUnit_iff_isUnit_det.mp hM).pow _
  · funext ⟨i,j⟩
    rw [move,Fintype.sum_prod_type,Finset.sum_eq_single i]
    · simp [flat,Matrix.mul_apply]
    · intro l _ hl
      simp [hl]
    · simp

private theorem row_pair (U V : Matrix ι ι k) (i j : ι)
    (hu : ∀ l, U j l = if l = i then U j i else if l = j then 1 else 0)
    (hne : i ≠ j) :
    (U * V) j i = U j i * V i i + V j i := by
  have h (l : ι) :
      U j l = (if l = i then U j i else 0) + (if l = j then 1 else 0) := by
    by_cases hl : l = i
    · subst l
      simp [hne]
    · simp [hu l,hl]
  rw [Matrix.mul_apply]
  conv_lhs => arg 2; ext l; rw [h l,add_mul]
  rw [Finset.sum_add_distrib]
  simp [ite_mul]

theorem block_motion (B : Matrix ι ι K) (Q R : Matrix ι ι k) (hQ : IsUnit Q) (i j : ι)
    (hi : ∀ l, Q i l = if l = i then Q i i else 0)
    (hj : ∀ l, Q j l = if l = i then Q j i else if l = j then 1 else 0)
    (hz : Q i i ≠ 0)
    (hB : ∀ l, B j l = if l = i then B j i else if l = j then 1 else 0)
    (hne : i ≠ j) :
    (B * (Q⁻¹ * R).map (algebraMap k K)) j i =
      B j i * algebraMap k K (R i i / Q i i) +
        algebraMap k K (R j i - Q j i * (R i i / Q i i)) := by
  let S := Q⁻¹ * R
  have he : Q * S = R := Q.mul_nonsing_inv_cancel_left R (Q.isUnit_iff_isUnit_det.mp hQ)
  have hii : S i i = R i i / Q i i := by
    have h : (Q * S) i i = Q i i * S i i := by
      rw [Matrix.mul_apply]
      conv_lhs => arg 2; ext l; rw [hi l]
      simp [ite_mul]
    rw [he] at h
    exact (eq_div_iff hz).mpr ((mul_comm _ _).trans h.symm)
  have hji : S j i = R j i - Q j i * (R i i / Q i i) := by
    have h := row_pair Q S i j hj hne
    rw [he,hii] at h
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h.symm)
  change (B * S.map (algebraMap k K)) j i = _
  rw [row_pair B _ i j hB hne,Matrix.map_apply,Matrix.map_apply,hii,hji]

end
end PeriodFactor.FiniteMotion
