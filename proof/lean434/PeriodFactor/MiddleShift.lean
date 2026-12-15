import PeriodFactor.TripleShift

/-!
# Recovering the normalized middle coordinate of a three-row comparison

Specialize the pair as a single tuple. The common diagonal identities then hold
on its entire locus. A principal open keeps both matrices invertible and
the distinguished entries distinct.
-/

namespace PeriodFactor.FiniteMotion
open MvPolynomial

private theorem joint_diagonal_points (k : Type*) [Field k] [IsAlgClosed k]
    {K ι : Type*} [Field K] [Algebra k K] [Fintype ι] [DecidableEq ι]
    {B C : Matrix ι ι K} {i m : ι}
    (h : ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 → aeval (flat C) p = 0)
    (hu : IsUnit B) (hv : IsUnit C)
    (h1 : C i i = B i i) (h2 : C m m = B m m) (h3 : C m i ≠ B m i) :
    ∃ Q R : Matrix ι ι k, Point (flat B) (flat Q) ∧ Point (flat B) (flat R) ∧
      IsUnit Q ∧ IsUnit R ∧ (R i i = Q i i) ∧ (R m m = Q m m) ∧ R m i ≠ Q m i := by
  let v := Sum.elim (flat B) (flat C)
  let p : MvPolynomial ((ι × ι) ⊕ (ι × ι)) k :=
    rename Sum.inl (detPoly ι k) * rename Sum.inr (detPoly ι k) *
      (X (Sum.inr (m,i)) - X (Sum.inl (m,i)))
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
    (right_ne_zero_of_mul hd)),he _ _ h1,he _ _ h2,
    sub_ne_zero.mp (right_ne_zero_of_mul hn)⟩
  · intro f hf
    have eq := huv (rename Sum.inl f) (by rw [aeval_rename]; exact hf)
    rw [aeval_rename] at eq
    exact eq
  · intro f hf
    have eq := huv (rename Sum.inr f) (by rw [aeval_rename]; exact h f hf)
    rw [aeval_rename] at eq
    exact eq

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] [DecidableEq ι]
    {B : Matrix ι ι K} {i m j : ι}

variable [Fintype ι]

private theorem ThreeRows.top_entry (h : ThreeRows B i m j)
    (M : Matrix ι ι K) (a : ι) : (B * M) i a = B i i * M i a := by
  rw [Matrix.mul_apply]
  conv_lhs => arg 2; ext l; rw [h.1 l]
  simp [ite_mul]

private theorem ThreeRows.second_entry (h : ThreeRows B i m j) (him : i ≠ m)
    (M : Matrix ι ι K) (a : ι) : (B * M) m a = B m i * M i a + B m m * M m a := by
  have e (l) : B m l = (if l = i then B m i else 0) + (if l = m then B m m else 0) := by
    rw [h.2.1 l]
    by_cases hl : l = i
    · subst l; simp [him]
    simp [hl]
  rw [Matrix.mul_apply]
  conv_lhs => arg 2; ext l; rw [e l, add_mul]
  rw [Finset.sum_add_distrib]
  simp [ite_mul]

/-- The numerator moves by the pivot times a nonzero scalar. The pivot stays fixed.
Cancelling that pivot in the ambient field does not localize the entry algebra. -/
theorem middle_motion [IsAlgClosed k]
    (hu : IsUnit B) (O : Ternary k B) (h : ThreeRows B i m j) (him : i ≠ m)
    (σ : K ≃ₐ[k] K) (hi : σ (B i i) = B i i) (hm : σ (B m m) = B m m)
    (hne : σ (B m i) ≠ B m i) :
    ∃ (L : Matrix (ι × ι) (ι × ι) k) (d : k),
      IsUnit L ∧ Preserves (flat B) L ∧ d ≠ 0 ∧
      move (flat B) L (m,m) = B m m ∧
      move (flat B) L (m,i) = B m i + B m m * algebraMap k K d := by
  have hc : ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 →
      aeval (flat (B.map σ)) p = 0 := by
    intro p hp
    have e := congrArg σ.toAlgHom hp
    rw [comp_aeval_apply,map_zero] at e
    exact e
  obtain ⟨Q,R,hQ,hR,uQ,uR,ei,em,ne⟩ :=
    joint_diagonal_points k (i := i) (m := m) hc hu
      (hu.map σ.toRingHom.mapMatrix) hi hm hne
  let M := Q⁻¹ * R
  have q : ThreeRows Q i m j := h.point hQ
  have r : ThreeRows R i m j := h.point hR
  obtain ⟨qi,qm⟩ := q.pivots uQ him
  have eq : Q * M = R := Q.mul_nonsing_inv_cancel_left R (Q.isUnit_iff_isUnit_det.mp uQ)
  have mi : M i i = 1 := by
    apply mul_left_cancel₀ qi
    rw [← q.top_entry,eq,ei,mul_one]
  have mz : M i m = 0 := by
    apply mul_left_cancel₀ qi
    rw [← q.top_entry,eq,r.1 m,if_neg him.symm,mul_zero]
  have mm : M m m = 1 := by
    have hm' := q.second_entry him M m
    rw [eq,em,mz,mul_zero,zero_add] at hm'
    apply mul_left_cancel₀ qm
    rw [mul_one]
    exact hm'.symm
  have mn : M m i ≠ 0 := by
    intro ha'
    have f := q.second_entry him M i
    rw [eq,mi,ha',mul_one,mul_zero,add_zero] at f
    exact ne f
  have hu' : IsUnit M := (Matrix.isUnit_nonsing_inv_iff.mpr uQ).mul uR
  obtain ⟨L,hL,e⟩ := right_matrix B M hu'
  have hp : Preserves (flat B) L := by
    intro p h0
    rw [e]
    exact O Q R hQ hR uQ uR p h0
  refine ⟨L,M m i,hL,hp,mn,?_,?_⟩ <;> rw [e] <;>
    simp only [flat,h.second_entry him,Matrix.map_apply,mi,mm,mz,map_zero,map_one,
      mul_one,mul_zero,zero_add]

/-- A polynomial expression for the ratio in the entry algebra, if available,
is already a translation observable on the original tuple. -/
theorem middle_shift [IsAlgClosed k] {x : K}
    (hu : IsUnit B) (O : Ternary k B) (h : ThreeRows B i m j) (him : i ≠ m)
    (hx : B m i = B m m * x) (ha : x ∈ Algebra.adjoin k (Set.range (flat B)))
    (σ : K ≃ₐ[k] K) (hi : σ (B i i) = B i i) (hm : σ (B m m) = B m m)
    (hne : σ (B m i) ≠ B m i) : Shift k (flat B) x := by
  obtain ⟨L,d,hL,hp,hd,e1,e2⟩ := middle_motion hu O h him σ hi hm hne
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨p,ep⟩ := ha
  change aeval (flat B) p = x at ep
  refine ⟨L,p,d,hL,hp,ep,hd,?_⟩
  have f := hp (X (m,i) - X (m,m) * p) (by
    rw [map_sub,map_mul,aeval_X,aeval_X,ep,sub_eq_zero]
    exact hx)
  rw [map_sub,map_mul,aeval_X,aeval_X,sub_eq_zero,e1,e2,hx] at f
  apply mul_left_cancel₀ (h.pivots hu him).2
  rw [mul_add]
  exact f.symm

end PeriodFactor.FiniteMotion
