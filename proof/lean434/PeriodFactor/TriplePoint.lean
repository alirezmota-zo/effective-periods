import PeriodFactor.MatrixOrbit

/-!
# Simultaneous specialization of two comparison points

Specialize the pair as a single tuple. The common row identities then hold
on its entire locus. A principal open keeps both matrices invertible and
the distinguished entries distinct.
-/

namespace PeriodFactor.FiniteMotion
open MvPolynomial

theorem joint_points (k : Type*) [Field k] [IsAlgClosed k]
    {K ι : Type*} [Field K] [Algebra k K] [Fintype ι] [DecidableEq ι]
    {B C : Matrix ι ι K} {i m j : ι}
    (h : ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 → aeval (flat C) p = 0)
    (hu : IsUnit B) (hv : IsUnit C)
    (h1 : ∀ l, C i l = B i l) (h2 : ∀ l, C m l = B m l) (h3 : C j i ≠ B j i) :
    ∃ Q R : Matrix ι ι k, Point (flat B) (flat Q) ∧ Point (flat B) (flat R) ∧
      IsUnit Q ∧ IsUnit R ∧ (∀ l, R i l = Q i l) ∧ (∀ l, R m l = Q m l) ∧ R j i ≠ Q j i := by
  let v := Sum.elim (flat B) (flat C)
  let p : MvPolynomial ((ι × ι) ⊕ (ι × ι)) k :=
    rename Sum.inl (detPoly ι k) * rename Sum.inr (detPoly ι k) *
      (X (Sum.inr (j,i)) - X (Sum.inl (j,i)))
  have hp : aeval v p ≠ 0 := by
    unfold p
    rw [map_mul,map_mul,aeval_rename,aeval_rename,eval_det,eval_det,map_sub,aeval_X,aeval_X]
    exact mul_ne_zero (mul_ne_zero (B.isUnit_iff_isUnit_det.mp hu).ne_zero
      (C.isUnit_iff_isUnit_det.mp hv).ne_zero) (sub_ne_zero.mpr h3)
  obtain ⟨u,huv,hn⟩ := exists_point p hp
  let Q := restore (u ∘ Sum.inl)
  let R := restore (u ∘ Sum.inr)
  have he (r l : ι) (e : C r l = B r l) : R r l = Q r l := by
    have hz := huv (X (Sum.inr (r,l)) - X (Sum.inl (r,l))) (by
      rw [map_sub,aeval_X,aeval_X,sub_eq_zero]
      exact e)
    rw [map_sub,aeval_X,aeval_X,sub_eq_zero] at hz
    exact hz
  unfold p at hn
  rw [map_mul,map_mul,aeval_rename,aeval_rename,eval_det,eval_det,map_sub,aeval_X,aeval_X] at hn
  have hd := left_ne_zero_of_mul hn
  refine ⟨Q,R,?_,?_,Q.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr
    (left_ne_zero_of_mul hd)),R.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr
    (right_ne_zero_of_mul hd)),fun l => he _ _ (h1 l),fun l => he _ _ (h2 l),
    sub_ne_zero.mp (right_ne_zero_of_mul hn)⟩
  · intro f hf
    have eq := huv (rename Sum.inl f) (by rw [aeval_rename]; exact hf)
    rw [aeval_rename] at eq
    exact eq
  · intro f hf
    have eq := huv (rename Sum.inr f) (by rw [aeval_rename]; exact h f hf)
    rw [aeval_rename] at eq
    exact eq

end PeriodFactor.FiniteMotion
